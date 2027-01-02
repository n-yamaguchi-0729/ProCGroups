"""Promote an existing main build without running Lean or Lake."""
import hashlib, json, os, re, shutil, sys, tarfile, time, urllib.request, zipfile
import subprocess as sp
from pathlib import Path, PurePosixPath

repo = os.environ['GITHUB_REPOSITORY']
run = os.environ['BUILD_RUN']
rev = os.environ['GITHUB_SHA']
tag = 'cache-' + rev + '-linux-x86_64'
temp = Path(os.environ['RUNNER_TEMP']) / 'release-cache'
limit = 1900 * 1024 * 1024


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def cmd(*args):
    return sp.check_output(args, text=True).strip()


def api(path, *opts):
    for i in range(4):
        try:
            return json.loads(cmd('gh', 'api', 'repos/' + repo + path, *opts))
        except sp.CalledProcessError:
            if opts or i == 3:
                raise
            time.sleep(3 * (i + 1))


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def guard():
    check(re.fullmatch('[0-9]+', run) and re.fullmatch('[0-9a-f]{40}', rev), 'Invalid input')
    info = api('/actions/runs/' + run)
    wf = 'libraries' if repo.endswith('/NYLL') else 'lean'
    check(info['head_branch'] == 'main' and info['head_repository']['full_name'] == repo
          and info['repository']['full_name'] == repo and not info['repository']['private']
          and info['event'] in ('push', 'workflow_dispatch') and str(info['id']) == run
          and info['path'] == '.github/workflows/' + wf + '.yml'
          and info['name'] == 'Lean', 'Not a public main Lean build')
    src = info['head_sha']
    check(re.fullmatch('[0-9a-f]{40}', src), 'Invalid build revision')
    check(cmd('git', 'rev-parse', 'HEAD') == rev, 'Checkout mismatch')
    if src != rev:
        sp.run(['git', 'merge-base', '--is-ancestor', src, rev], check=True)
        sp.run(['git', 'diff', '--exit-code', '--quiet', src, rev, '--',
                '*.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                '.github/workflows/proof-check.yml'], check=True)
    return src


def release():
    return next((r for r in api('/releases?per_page=100') if r['tag_name'] == tag), None)


def successful():
    # Proof checks continue independently of cache availability.
    jobs = api('/actions/runs/' + run + '/jobs?filter=latest&per_page=100')['jobs']
    for name in ('verify / audit', 'verify / build'):
        rows = [j for j in jobs if j['name'] == name]
        check(len(rows) <= 1, 'Ambiguous build')
        if not rows or rows[0]['status'] != 'completed':
            return False
        check(rows[0]['conclusion'] == 'success', name + ' did not succeed')
    return True


def locate():
    end = time.monotonic() + 295 * 60
    while not successful():
        check(api('/actions/runs/' + run)['status'] != 'completed', 'No successful build')
        if time.monotonic() > end:
            print('Waiting for the completion event for this run.')
            return
        print('Waiting for build', run, flush=True)
        time.sleep(75)
    existing = release()
    if existing and not existing['draft']:
        check(any(a['name'] == 'cache-manifest.json' for a in existing['assets']),
              'Unexpected published release')
        print('Already published:', existing['html_url'])
        return
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        print('ready=true', file=f)


def retrieve(src):
    rows = api('/actions/runs/' + run + '/artifacts?name=lean-objects&per_page=100')['artifacts']
    objects = [a for a in rows if a['name'] == 'lean-objects' and not a['expired']]
    check(len(objects) == 1, 'Missing or ambiguous lean-objects')
    artifact = objects[0]
    origin = artifact['workflow_run']
    check(origin['head_sha'] == src and str(origin['id']) == run and origin['head_branch'] == 'main'
          and origin['repository_id'] == origin['head_repository_id'], 'Wrong artifact origin')
    archive = temp / 'artifact.zip'
    url = 'https://api.github.com/repos/' + repo + '/actions/artifacts/' + str(artifact['id']) + '/zip'
    for i in range(3):
        req = urllib.request.Request(url, headers={'User-Agent': 'Lean-cache-publisher'})
        req.add_unredirected_header('Authorization', 'Bearer ' + os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(req, timeout=150) as response, archive.open('wb') as sink:
                shutil.copyfileobj(response, sink, 4 * 1024 * 1024)
            if 'sha256:' + sha(archive) == artifact['digest']:
                break
        except OSError:
            if i == 2:
                raise
        time.sleep(3)
    else:
        raise RuntimeError('Artifact digest mismatch')
    obj = temp / 'objects.tar.zst'
    with zipfile.ZipFile(archive) as z:
        check(sorted(z.namelist()) == ['objects.sha256', obj.name], 'Unexpected artifact contents')
        expected = z.read('objects.sha256').decode('ascii').split()
        with z.open(obj.name) as f, obj.open('wb') as sink:
            shutil.copyfileobj(f, sink, 4 * 1024 * 1024)
    archive.unlink()
    checksum = sha(obj)
    check(expected == [checksum, obj.name], 'Object checksum mismatch')
    return artifact, obj, checksum


def inspect_archive(obj):
    roots = ('.lake/build', '.lake/packages/Stacks/.lake/build')
    oleans = [set(), set()]
    with sp.Popen(['zstd', '-dc', str(obj)], stdout=sp.PIPE) as p:
        with tarfile.open(fileobj=p.stdout, mode='r|', bufsize=1024 * 1024) as tar:
            for member in tar:
                name = member.name
                check('..' not in PurePosixPath(name).parts and (member.isfile() or member.isdir()),
                      'Unsafe member: ' + name)
                root = next((r for r in roots if name == r or name.startswith(r + '/')), None)
                check(root, 'Unexpected path: ' + name)
                if member.isfile() and name.endswith('.olean') and name.startswith(root + '/lib/lean/'):
                    oleans[roots.index(root)].add(name[len(root + '/lib/lean/'):])
        while p.stdout.read(1024 * 1024):
            pass
        check(p.wait() == 0, 'Invalid zstd stream')
    files = cmd('git', 'ls-files', '--', 'Nyll.lean', 'Nyll').splitlines()
    expected = {f[:-5] + '.olean' for f in files if f.endswith('.lean')}
    missing = expected - oleans[0]
    check(expected and not missing, 'Missing modules: ' + str(sorted(missing)[:6]))
    return {'Nyll': len(expected), 'Stacks': len(oleans[1])}


def pieces(obj):
    if obj.stat().st_size <= limit:
        return [obj]
    sp.run(['split', '-b', str(limit), '--numeric-suffixes=1', '-a', '3',
            str(obj), str(obj) + '.part-'], check=True)
    parts = sorted(temp.glob('objects.tar.zst.part-*'))
    check(sum(p.stat().st_size for p in parts) == obj.stat().st_size, 'Split failed')
    return parts


def upload(paths, title, notes):
    r = release()
    if not r:
        options = ['-X', 'POST', '-f', 'tag_name=' + tag, '-f', 'target_commitish=' + rev,
                   '-f', 'name=' + title, '-f', 'body=' + notes, '-F', 'draft=true']
        r = api('/releases', *options)
    check(r['draft'] and r['target_commitish'] == rev and r['body'].replace('\r\n', '\n').strip() == notes.strip(),
          'Release already exists with different metadata')
    route = '/releases/' + str(r['id'])
    expected = {p.name: ('sha256:' + sha(p), p.stat().st_size) for p in paths}

    def assets(item):
        return {a['name']: (a['digest'], a['size']) for a in item['assets'] if a['state'] == 'uploaded'}

    for path in paths:
        for attempt in range(4):
            current = api(route)
            check(current['draft'], 'Unexpected release change')
            if assets(current).get(path.name) == expected[path.name]:
                break
            check(not any(a['name'] == path.name and a['state'] == 'uploaded' for a in current['assets']),
                  'Different asset in draft')
            if attempt == 3:
                raise RuntimeError('Upload failed: ' + path.name)
            print('Uploading', path.name, flush=True)
            sp.run(['gh', 'release', 'upload', tag, str(path), '--repo', repo, '--clobber'], check=False)
            time.sleep(2 + attempt * 3)
    check(assets(api(route)) == expected, 'Unexpected release assets')
    check(api('/git/ref/heads/main')['object']['sha'] == rev, 'main advanced')
    final = api(route, '-X', 'PATCH', '-F', 'draft=false', '-f', 'make_latest=true')
    check(not final['draft'] and assets(final) == expected, 'Release verification failed')
    check(api('/git/ref/tags/' + tag)['object']['sha'] == rev, 'Tag mismatch')
    print(final['html_url'])


def publish(src):
    check(successful(), 'Build has not succeeded')
    publish_checked(src)


def publish_checked(src):
    temp.mkdir()
    artifact, obj, checksum = retrieve(src)
    counts = inspect_archive(obj)
    print('Build modules:', counts, flush=True)
    parts = pieces(obj)
    toolchain = Path('lean-toolchain').read_text().strip()
    pins = {p['name']: p.get('rev') for p in json.loads(Path('lake-manifest.json').read_text())['packages']}
    manifest = temp / 'cache-manifest.json'
    payload = dict(schema='nyll-public-build-cache-v2', repository=repo, commit=rev,
                   build_commit=src, run_id=int(run), artifact_id=artifact['id'],
                   artifact_digest=artifact['digest'], platform='linux-x86_64',
                   lean_toolchain=toolchain, dependencies=pins, modules=counts,
                   archive=obj.name, sha256=checksum,
                   assets=[dict(name=p.name, size=p.stat().st_size, sha256=sha(p)) for p in parts])
    manifest.write_text(json.dumps(payload, indent=2) + '\n')
    sums = temp / 'SHA256SUMS'
    sums.write_text(''.join(sha(p) + '  ' + p.name + '\n' for p in [manifest, *parts]))
    join = 'cat objects.tar.zst.part-* > objects.tar.zst\n' if len(parts) > 1 else ''
    title = 'Lean ' + toolchain.split(':v')[-1] + ' build cache · Linux x86_64 · ' + rev[:10]
    notes = f"""Build cache for **{repo}** at `{rev}`. Includes {counts['Nyll']:,} Nyll and {counts['Stacks']:,} Stacks module objects.

[Original main build](https://github.com/{repo}/actions/runs/{run}) at `{src}`. The Lean sources and pinned dependencies match the release. This release records build success only. NanoDa and Lean kernel checks are tracked separately.

### Restore on Linux x86_64

Run in a clean clone with GitHub CLI, elan and zstd installed. Mathlib is fetched from its own cache.

~~~bash
set -euo pipefail
git checkout --detach {rev}
lake exe cache get Mathlib
d=$(mktemp -d)
gh release download {tag} --repo {repo} -D "$d"
(
  cd "$d"
  sha256sum -c SHA256SUMS
  {join}echo '{checksum}  objects.tar.zst' | sha256sum -c -
)
tar --zstd -xf "$d/objects.tar.zst"
lake --no-ansi --rehash --no-build --wfail build +Nyll
~~~
"""
    upload([*parts, manifest, sums], title, notes)


if __name__ == '__main__':
    source = guard()
    if sys.argv[1] == 'locate':
        locate()
    elif sys.argv[1] == 'publish':
        publish(source)
    else:
        raise ValueError('Expected locate or publish')
