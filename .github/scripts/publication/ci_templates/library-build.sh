#!/usr/bin/env bash
# Copyright 2026 Naganori Yamaguchi.
# Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
# https://github.com/n-yamaguchi-0729
# Run a normal Lake stage and preserve enough disk space for runner diagnostics.
set -euo pipefail

if [[ "${GITHUB_ACTIONS:-}" != true || "${RUNNER_ENVIRONMENT:-}" != github-hosted ]]; then
  echo 'This disk-guarded build is restricted to ephemeral GitHub-hosted runners.' >&2
  exit 2
fi
if (( $# < 1 )) || [[ ! "$1" =~ ^(depth[123](-[a-z0-9-]+)?|library-[a-z0-9-]+|all)$ ]]; then
  echo 'Usage: library-build.sh library-name --library Prefix | all +Nyll.All' >&2
  exit 2
fi
stage="$1"
shift
planner="${LIBRARY_PLANNER:-.github/scripts/build_stage.py}"
config="${LIBRARY_CONFIG:-.github/scripts/manifest-config.json}"
mkdir -p tmp/ci-libraries

if [[ "${1:-}" == --group ]]; then
  if (( $# != 2 )); then
    echo 'A checkpoint requires one stage-list JSON file.' >&2
    exit 2
  fi
  group_dir="tmp/ci-libraries/$stage-group-plan"
  python3 -B "$planner" --root . --config "$config" --libraries-file "$2" \
    --output "$group_dir" --plan-only
  python3 -B - "$group_dir/snapshot.json" > "$group_dir/stages.txt" <<'PYGROUP'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as stream:
    for row in json.load(stream)["plans"]:
        print(row["stage"])
PYGROUP
  # A single cumulative budget leaves five minutes for cleanup within the step.
  export LIBRARY_DEADLINE_EPOCH="$(($(date +%s) + 17700))"
  child=''
  stop_group() {
    if [[ -n "$child" ]]; then
      kill -TERM "$child" 2>/dev/null || true
      wait "$child" 2>/dev/null || true
    fi
  }
  trap stop_group EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM
  group_status=0
  while IFS= read -r substage; do
    bash "$0" "$substage" --plan "$group_dir/$substage.json" &
    child=$!
    wait "$child" || group_status=$?
    child=''
    if (( group_status != 0 )); then break; fi
  done < "$group_dir/stages.txt"
  python3 -B "$planner" --root . --finish-group "$group_dir/snapshot.json" \
    --output "tmp/ci-libraries/$stage-checkpoint.json" || group_status=$?
  exit "$group_status"
fi

plan_dir="tmp/ci-libraries/$stage-plan"
if [[ "${1:-}" == --plan ]]; then
  if (( $# != 2 )); then
    echo 'A preplanned stage requires exactly one receipt.' >&2
    exit 2
  fi
  plan_path="$2"
elif [[ "${1:-}" == --library ]]; then
  if (( $# != 2 )); then
    echo 'A library stage requires exactly one audited prefix.' >&2
    exit 2
  fi
  python3 -B "$planner" --root . --library "$2" --stage "$stage" \
    --config "$config" --output "$plan_dir" --plan-only
  plan_path="$plan_dir/receipt.json"
else
  if (( $# == 0 )); then
    echo 'Missing Lake target.' >&2
    exit 2
  fi
  if [[ "$stage" == all ]]; then set -- "$@" +Nyll; fi
  for target in "$@"; do
    if [[ ! "$target" =~ ^\+[A-Za-z0-9_.]+$ ]]; then
      echo 'Invalid Lake target.' >&2
      exit 2
    fi
  done
  python3 -B "$planner" --root . --targets "$@" --stage "$stage" \
    --config "$config" --output "$plan_dir" --plan-only
  plan_path="$plan_dir/receipt.json"
fi
result="tmp/ci-libraries/$stage-result.json"
# This consumes the sealed plan; it never generates that plan a second time.
python3 -B "$planner" --root . --use-plan "$plan_path" --stage "$stage" \
  --output "$result" > "tmp/ci-libraries/$stage-targets.txt"
mapfile -t targets < "tmp/ci-libraries/$stage-targets.txt"
set -- "${targets[@]}"

mkdir -p tmp/ci-libraries
log="tmp/ci-libraries/$stage.log"
command_usage="tmp/ci-libraries/$stage-usage.txt"
minimum_free_kib=2097152
build_pid=''
command_executed=false
cleanup() {
  if [[ -n "$build_pid" ]] && kill -0 "$build_pid" 2>/dev/null; then
    kill -TERM -- "-$build_pid" 2>/dev/null || true
    sleep 2
    kill -KILL -- "-$build_pid" 2>/dev/null || true
    wait "$build_pid" 2>/dev/null || true
  fi
}
finish() {
  local status=$?
  cleanup
  local executed=()
  if [[ "$command_executed" == true ]]; then
    executed+=(--command-executed --command-usage "$command_usage")
  fi
  python3 -B "$planner" --root . --use-plan "$plan_path" --stage "$stage" \
    --output "$result" --exit-code "$status" "${executed[@]}" || status=$?
  exit "$status"
}
trap finish EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
if (( $# == 0 )); then
  echo "No included sources in this optional sublibrary."
  exit 0
fi
if [[ -n "${LIBRARY_DEADLINE_EPOCH:-}" ]] && (( $(date +%s) >= LIBRARY_DEADLINE_EPOCH )); then
  echo '::error::Checkpoint build budget exhausted.' >&2
  exit 124
fi

available_kib() {
  df -Pk . "${RUNNER_TEMP:-.}" / | awk 'NR > 1 && (!seen++ || $4 < free) { free=$4 } END { print free }'
}
free_kib="$(available_kib)"
if (( free_kib < minimum_free_kib )); then
  echo "::error::Insufficient disk space before $stage: $free_kib KiB free." | tee "$log"
  exit 1
fi

# Give Lake and tee one process group, so a capacity failure stops this stage only.
setsid bash -c '
  set -o pipefail
  log="$1"
  usage="$2"
  shift 2
  command=(lake --wfail --no-ansi build "$@")
  if [[ -x /usr/bin/time ]]; then
    /usr/bin/time --quiet --output "$usage" --format "%e %U %S %M" "${command[@]}" 2>&1 | tee "$log"
  else
    TIMEFORMAT="%R %U %S"
    { time "${command[@]}" 2>&1; } 2>"$usage" | tee "$log"
  fi
' bash "$log" "$command_usage" "$@" &
build_pid=$!
command_executed=true
capacity_failed=false
polls=0
while kill -0 "$build_pid" 2>/dev/null; do
  if [[ -n "${LIBRARY_DEADLINE_EPOCH:-}" ]] && (( $(date +%s) >= LIBRARY_DEADLINE_EPOCH )); then
    echo '::error::Checkpoint build budget exhausted.' | tee -a "$log"
    exit 124
  fi
  free_kib="$(available_kib)"
  if (( free_kib < minimum_free_kib )); then
    capacity_failed=true
    cleanup
    echo "::error::Disk capacity guard stopped $stage with $free_kib KiB free." | tee -a "$log"
    break
  fi
  (( polls += 1 ))
  if (( polls % 15 == 0 )); then
    echo "$stage: $free_kib KiB free" | tee -a tmp/ci-libraries/capacity.log
  fi
  sleep 2
done
status=0
wait "$build_pid" || status=$?
build_pid=''
if [[ "$capacity_failed" == true ]]; then
  exit 1
fi
if (( status != 0 )); then
  exit "$status"
fi
