"""Exercise the actual CI planner with its distributed header parser, without Lean.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
https://github.com/n-yamaguchi-0729
"""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import json
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ci_templates import generate_manifest
with patch.dict(sys.modules, {'generate_manifest': generate_manifest}):
    from ci_templates import build_stage


class BuildStageTests(unittest.TestCase):
    def setUp(self):
        scratch = Path.cwd() / 'tmp/cft-ci-tests'
        scratch.mkdir(parents=True, exist_ok=True)
        self.directory = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        sources = {
            'Nyll.Base.Needed': 'theorem needed : True := by trivial\n',
            'Nyll.Target.Result': 'module\npublic meta import\n /- dependency -/ Nyll.Base.Needed\n'
                                  'def text := "import Nyll.Target.All"\n',
            'Nyll.Target.All': 'import -- multiline\n Nyll.Target.Result\n'}
        self.manifest = {'moduleRows': {}}
        self.depths = {'Base': 1, 'Target': 2}
        for name, source in sources.items():
            path = name.replace('.', '/') + '.lean'
            self.manifest['moduleRows'][name] = {'path': path, 'owner': name.split('.')[1]}
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(source)

    def fixture_bundle(self, stages=None):
        graph = {name: {target for target, _, _ in generate_manifest.header_imports(
            (self.root / row['path']).read_text()) if target in self.manifest['moduleRows']}
            for name, row in self.manifest['moduleRows'].items()}
        for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'planner.py', 'audit.py'):
            (self.root / name).write_text(name)
        config = self.root / 'policy.json'
        config.write_text(json.dumps({'depths': self.depths}))
        hashes = build_stage.snapshot(self.root, self.manifest)
        report = {'staticPassed': True, 'allPhysicalSourcesMapped': True,
                  'sourceSha256': {p: h for p, h in hashes.items() if p.endswith('.lean')},
                  'configurationSha256': {p: h for p, h in hashes.items() if not p.endswith('.lean')}, 'errors': []}
        output = self.root / 'plans'
        with patch.object(generate_manifest, 'analyze_snapshot', return_value=(self.manifest, report, graph)), \
             patch.object(generate_manifest, '__file__', str(self.root / 'audit.py')), \
             patch.object(build_stage, '__file__', str(self.root / 'planner.py')):
            build_stage.plan_bundle(self.root, config, stages or [
                {'stage': 'target', 'library': 'Target'}], output)
        return output

    def test_actual_planner_understands_multiline_modified_headers(self):
        self.assertEqual(build_stage.plan(self.root, self.manifest, 2, self.depths),
                         (['Nyll.Target.All'], 2))
        self.assertEqual(build_stage.plan(self.root, self.manifest, 1, self.depths),
                         (['Nyll.Base.Needed'], 1))

    def test_library_selection_uses_only_present_source_frontier(self):
        self.assertEqual(build_stage.library_plan(self.root, self.manifest, 'Target', self.depths),
                         (['Nyll.Target.All'], 2))
        self.assertEqual(build_stage.library_plan(self.root, self.manifest, 'Target.Result', self.depths),
                         (['Nyll.Target.Result'], 1))

    def test_missing_optional_sublibrary_is_empty_but_unknown_owner_rejected(self):
        self.assertEqual(build_stage.library_plan(self.root, self.manifest, 'Target.Optional', self.depths),
                         ([], 0))
        with self.assertRaisesRegex(ValueError, 'Unknown library selector'):
            build_stage.library_plan(self.root, self.manifest, 'Missing', self.depths)

    def test_entrypoint_cache_stage_builds_real_root_aggregates(self):
        (self.root / 'Nyll.lean').write_text('import Nyll.Target.All\n')
        self.manifest['moduleRows']['Nyll'] = {'path': 'Nyll.lean', 'owner': 'EntryPoint'}
        self.assertEqual(build_stage.library_plan(self.root, self.manifest, 'EntryPoint', self.depths),
                         (['Nyll'], 1))

    def test_reverse_depth_import_is_rejected(self):
        (self.root / 'Nyll/Base/Needed.lean').write_text('import\n Nyll.Target.Result\n')
        with self.assertRaisesRegex(ValueError, 'Reverse-depth import'):
            build_stage.plan(self.root, self.manifest, 1, self.depths)

    def test_cyclic_frontier_is_rejected(self):
        (self.root / 'Nyll/Target/Result.lean').write_text('import Nyll.Target.All\n')
        with self.assertRaisesRegex(ValueError, 'frontier omits modules'):
            build_stage.plan(self.root, self.manifest, 2, self.depths)

    def test_malformed_header_is_rejected(self):
        (self.root / 'Nyll/Target/Result.lean').write_text('import\n def result := 1\n')
        with self.assertRaisesRegex(ValueError, 'Lean header'):
            build_stage.plan(self.root, self.manifest, 2, self.depths)

    def test_audited_graph_avoids_reparsing_and_rejects_foreign_modules(self):
        graph = {'Nyll.Base.Needed': set(), 'Nyll.Target.Result': {'Nyll.Base.Needed'},
                 'Nyll.Target.All': {'Nyll.Target.Result'}}
        with patch.object(generate_manifest, 'header_imports', side_effect=AssertionError('reparsed')):
            self.assertEqual(build_stage.library_plan(self.root, self.manifest, 'Target', self.depths, graph),
                             (['Nyll.Target.All'], 2))
        with self.assertRaisesRegex(ValueError, 'graph differs'):
            build_stage.library_plan(self.root, self.manifest, 'Target', self.depths, {})

    def test_shared_plan_is_not_a_build_result_and_preserves_every_selector(self):
        output = self.fixture_bundle([{'stage': 'base', 'library': 'Base'},
                                      {'stage': 'target', 'library': 'Target'}])
        for stage in ('base', 'target'):
            receipt, shared = build_stage.load_plan(self.root, output / (stage + '.json'), stage)
            self.assertTrue(receipt['planOnly'])
            self.assertFalse(receipt['passed'])
            self.assertNotIn('sourceConfigSHA256', receipt)
            self.assertEqual([row['stage'] for row in shared['plans']], ['base', 'target'])
        with self.assertRaises(FileExistsError):
            self.fixture_bundle()

    def test_plan_rejects_new_physical_source_and_policy_changes(self):
        output = self.fixture_bundle()
        added = self.root / 'Nyll/Target/New.lean'
        added.write_text('theorem new : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'inventory changed'):
            build_stage.load_plan(self.root, output / 'target.json')
        added.unlink()
        (self.root / 'policy.json').write_text(json.dumps({'depths': self.depths, 'extra': True}))
        with self.assertRaisesRegex(ValueError, 'inventory changed'):
            build_stage.load_plan(self.root, output / 'target.json')

    def test_plan_rejects_tampered_frontier_and_snapshot_escape(self):
        output = self.fixture_bundle()
        path = output / 'target.json'
        original = json.loads(path.read_text())
        tampered = dict(original, frontier=['Nyll.Base.Needed'])
        path.write_text(json.dumps(tampered))
        with self.assertRaisesRegex(ValueError, 'selector/frontier'):
            build_stage.load_plan(self.root, path)
        original['snapshot']['path'] = '../policy.json'
        path.write_text(json.dumps(original))
        with self.assertRaisesRegex(ValueError, 'escapes'):
            build_stage.load_plan(self.root, path)

    def test_failed_result_and_unexecuted_stage_cannot_complete_checkpoint(self):
        output = self.fixture_bundle([{'stage': 'base', 'library': 'Base'},
                                      {'stage': 'target', 'library': 'Target'}])
        result = self.root / 'base-result.json'
        plan_path = output / 'base.json'
        with redirect_stdout(StringIO()):
            build_stage.result_record(self.root, plan_path, 'base', result)
        self.assertEqual(build_stage.result_record(self.root, plan_path, 'base', result, 4), 4)
        checkpoint = self.root / 'checkpoint.json'
        self.assertEqual(build_stage.finish_group(self.root, output / 'snapshot.json', checkpoint), 1)
        receipt = json.loads(checkpoint.read_text())
        self.assertEqual(receipt['failedStages'], ['base'])
        self.assertEqual(receipt['unexecutedStages'], ['target'])
        self.assertEqual(receipt['completedStages'], [])

    def test_successful_command_cannot_hide_changed_source(self):
        output = self.fixture_bundle()
        result = self.root / 'target-result.json'
        with redirect_stdout(StringIO()):
            build_stage.result_record(self.root, output / 'target.json', 'target', result)
        (self.root / 'Nyll/Target/Result.lean').write_text('import Nyll.Base.Needed\n')
        self.assertEqual(build_stage.result_record(self.root, output / 'target.json', 'target', result, 0), 1)
        receipt = json.loads(result.read_text())
        self.assertEqual(receipt['actualExitCode'], 0)
        self.assertFalse(receipt['passed'])
        self.assertFalse(receipt['sourceConfigUnchanged'])

    def test_command_usage_is_separate_from_stage_wall_time_and_success(self):
        output = self.fixture_bundle()
        plan_path = output / 'target.json'
        usage = self.root / 'target-usage.txt'
        cases = {'measured': ('1.25 0.40 0.15 48\n', (1.25, 0.40, 0.15, 49152)),
                 'bash-fallback': ('1.25 0.40 0.15\n', (1.25, 0.40, 0.15, None)),
                 'invalid': ('NaN 0.40 0.15 48\n', None), 'missing': (None, None)}
        for label, (content, expected) in cases.items():
            with self.subTest(label=label):
                result = self.root / (label + '-result.json')
                if content is None:
                    usage.unlink(missing_ok=True)
                else:
                    usage.write_text(content)
                with redirect_stdout(StringIO()):
                    build_stage.result_record(self.root, plan_path, 'target', result)
                self.assertEqual(build_stage.result_record(self.root, plan_path, 'target', result,
                    3, command_executed=True, command_usage=usage), 3)
                receipt = json.loads(result.read_text())
                self.assertFalse(receipt['passed'])
                self.assertIsNone(receipt['compilerExecutions'])
                measured = receipt['commandResources']
                if expected is None:
                    self.assertIsNone(measured)
                else:
                    self.assertEqual(tuple(measured[key] for key in ('elapsedSeconds',
                        'userCPUSeconds', 'systemCPUSeconds', 'peakRSSBytes')), expected)

    def test_complete_checkpoint_needs_every_actual_result_and_keeps_final_snapshot(self):
        output = self.fixture_bundle([{'stage': 'base', 'library': 'Base'},
                                      {'stage': 'target', 'library': 'Target'}])
        for stage in ('base', 'target'):
            result = self.root / (stage + '-result.json')
            with redirect_stdout(StringIO()):
                build_stage.result_record(self.root, output / (stage + '.json'), stage, result)
            self.assertEqual(build_stage.result_record(self.root, output / (stage + '.json'), stage,
                                                      result, 0, command_executed=True), 0)
        checkpoint = self.root / 'checkpoint.json'
        self.assertEqual(build_stage.finish_group(self.root, output / 'snapshot.json', checkpoint), 0)
        self.assertEqual(json.loads(checkpoint.read_text())['completedStages'], ['base', 'target'])
        (self.root / 'Nyll/New.lean').write_text('import Mathlib.Init\n')
        self.assertEqual(build_stage.finish_group(self.root, output / 'snapshot.json', checkpoint), 1)

    def test_partial_cache_namespace_is_separate_and_complete_requires_a_receipt(self):
        self.fixture_bundle()
        environment = {'BUILD_OUTCOME': 'failure', 'COMPLETE_CACHE_KEY': 'proof-v1-sha-all',
                       'PARTIAL_CACHE_KEY': 'partial-v1-sha-all', 'GITHUB_SHA': 'a' * 40}
        output = self.root / 'target-cache.json'
        with patch.dict(os.environ, environment, clear=True):
            build_stage.cache_state(self.root, 'target', output)
            self.assertEqual(json.loads(output.read_text())['state'], 'partial')
            os.environ['BUILD_OUTCOME'] = 'success'
            with self.assertRaisesRegex(ValueError, 'successful actual'):
                build_stage.cache_state(self.root, 'target', output)
            os.environ['BUILD_OUTCOME'] = 'failure'
            os.environ['PARTIAL_CACHE_KEY'] = 'proof-v1-sha-all-partial'
            with self.assertRaisesRegex(ValueError, 'separate key namespace'):
                build_stage.cache_state(self.root, 'target', output)

    def test_real_audit_returns_the_same_graph_to_multiple_stage_plans(self):
        pin = 'a' * 40
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        (self.root / 'lakefile.toml').write_text('''name = "Nyll"
[leanOptions]
autoImplicit = false
linter.unusedVariables = true
linter.missingDocs = true
weak.linter.mathlibStandardSet = true
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "''' + pin + '''"
[[lean_lib]]
name = "Nyll"
globs = ["Nyll.+"]
''')
        (self.root / 'lake-manifest.json').write_text(json.dumps({'packages': [
            {'name': 'mathlib', 'type': 'git', 'rev': pin,
             'url': 'https://github.com/leanprover-community/mathlib4'}]}))
        config = {'owners': {'Base': ['Nyll.Base'], 'Target': ['Nyll.Target']},
                  'roots': ['Nyll.Target.All'], 'depths': self.depths,
                  'leanToolchain': 'leanprover/lean4:v4.35.0', 'mathlibRevision': pin,
                  'enforceSourcePolicy': True}
        manifest, report, graph = generate_manifest.analyze_snapshot(self.root, config)
        self.assertTrue(report['staticPassed'], report['errors'])
        self.assertEqual(generate_manifest.analyze(self.root, config), (manifest, report))
        with patch.object(generate_manifest, 'header_imports', side_effect=AssertionError('reparsed')):
            self.assertEqual(build_stage.library_plan(self.root, manifest, 'Base', self.depths, graph),
                             (['Nyll.Base.Needed'], 1))
            self.assertEqual(build_stage.library_plan(self.root, manifest, 'Target', self.depths, graph),
                             (['Nyll.Target.All'], 2))


if __name__ == '__main__':
    unittest.main()
