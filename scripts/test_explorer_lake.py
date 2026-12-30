"""Exercise the Explorer's Lake boundary without loading the evidence modules."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class ExplorerLake(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ('tools/fixture-env.py', 'tools/compiler-explorer/check.sh',
                     'tools/compiler-explorer/fixture-lake.sh'):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, dest)
        example = self.root / 'examples/compiler-explorer'
        (example / 'manifests').mkdir(parents=True)
        (example / 'expected-status.txt').write_text('one proved obligation\n')
        self.tool('lake', '''
            echo "$1" >> calls
            if [[ $1 == build ]]; then
                [[ $2 == --wfail && $3 == cexplorer-export ]]
                exit 0
            fi
            [[ $1 == env ]]
            shift
            export LEAN_PATH=standalone
            exec "$@"
        ''')
        self.tool('probe', '''
            [[ $LEAN_PATH == "$EXPECTED" && $LAKE == "$PWD/lake" ]]
            [[ -z ${SILMARIL_FIXTURE_ENV:-} && -z ${SILMARIL_EXPLORER_LAKE:-} ]]
            if [[ $1 == replay ]]; then echo passed >&4; fi
            echo "${LEAN_REPLAY_JOBS-unset}" > "$1.jobs"
            echo "$1" >> probes
            if [[ $1 == "$FAIL" ]]; then exit 23; fi
        ''')
        self.tool('tools/compiler-explorer/field-cast-runtime/check.sh', '''
            field_cast_targets=()
            check_field_cast() { "$LAKE" env ./probe field; }
        ''')
        self.tool('tools/compiler-explorer/replay.sh', 'exec "$LAKE" env ./probe replay 4>progress')
        self.tool('driver', '''
            case $2 in
              */test_replay.py) exec ./probe tests ;;
              *) [[ $LEAN_PATH == host ]] ;;
            esac
            case $3 in
              verify) exec "$LAKE" env ./probe export ;;
              status) cat examples/compiler-explorer/expected-status.txt ;;
            esac
        ''')

    def tool(self, name, body):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text('#!/bin/bash\nset -eu\n' + body + '\n')
        path.chmod(0o755)

    def check(self, shared, fail='', **settings):
        env = os.environ.copy()
        for name in ('CHECK_JOBS', 'LEAN_REPLAY_JOBS'):
            env.pop(name, None)
        env.update(settings)
        snapshot = self.root / 'shared environment.json'
        snapshot.write_text(json.dumps([{'LEAN_PATH': 'shared path'}, []]))
        for name in ('calls', 'probes'):
            (self.root / name).write_text('')
        result = subprocess.run(['tools/compiler-explorer/check.sh'], cwd=self.root,
                                env=dict(env, LAKE=str(self.root / 'lake'), PYTHON='./driver',
                                         LEAN_PATH='host', SILMARIL_FIXTURE_ENV=str(snapshot) if shared else '',
                                         EXPECTED='shared path' if shared else 'standalone', FAIL=fail),
                                capture_output=True, text=True, timeout=30)
        self.assertEqual((self.root / 'calls').read_text().splitlines(),
                         ['build'] + ([] if shared else ['env'] * 4))
        return result

    def test_setup_is_shared_only_for_prebuilt_children(self):
        for shared in (True, False):
            with self.subTest(shared=shared):
                result = self.check(shared)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual((self.root / 'progress').read_text(), 'passed\n')
                self.assertCountEqual((self.root / 'probes').read_text().splitlines(),
                                      ['field', 'replay', 'tests', 'export'])

    def test_extra_replay_slots_only_for_wide_prebuilt_checks(self):
        for shared, width, expected in ((True, '7', 'unset'), (True, '8', '6'), (True, '16', '6'),
                                        (False, '8', 'unset'), (True, 'invalid', 'unset')):
            with self.subTest(shared=shared, width=width):
                result = self.check(shared, CHECK_JOBS=width)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual((self.root / 'replay.jobs').read_text().strip(), expected)
                for stage in ('field', 'tests', 'export'):
                    self.assertEqual((self.root / f'{stage}.jobs').read_text().strip(), 'unset')

        result = self.check(True, 'replay', CHECK_JOBS='8')
        self.assertEqual(result.returncode, 23, result.stderr)
        self.assertNotIn('compiler explorer: ok', result.stdout)

    def test_wide_check_passes_overrides_to_replay_for_validation(self):
        for limit in ('1', '3', '0', 'invalid', ''):
            with self.subTest(limit=limit):
                result = self.check(True, CHECK_JOBS='8', LEAN_REPLAY_JOBS=limit)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual((self.root / 'replay.jobs').read_text().strip(), limit)

    def test_each_failure_rejects_the_check(self):
        for stage in ('field', 'replay', 'tests', 'export'):
            with self.subTest(stage=stage):
                result = self.check(True, stage)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(stage, (self.root / 'probes').read_text().splitlines())
                self.assertNotIn('compiler explorer: ok', result.stdout)

    def test_broken_snapshot_never_launches_the_probe(self):
        result = subprocess.run(['tools/compiler-explorer/fixture-lake.sh', 'env', 'touch', 'unexpected'],
                                cwd=self.root, capture_output=True,
                                env=dict(os.environ, SILMARIL_EXPLORER_LAKE=str(self.root / 'lake'),
                                         SILMARIL_FIXTURE_ENV='missing.json'))
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((self.root / 'unexpected').exists())


if __name__ == '__main__':
    unittest.main()
