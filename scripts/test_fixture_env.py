"""Exercise the prebuilt group launcher without a Lean installation."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]


class FixtureEnvironment(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("tools/fixture-env.py", "tests/languages/python/source-scope/check_intake.py"):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, dest)
        self.tool("custom-lake", '''
            echo setup
            test "$1" = env
            test -z "$FAIL_SETUP"
            shift
            export LEAN_PATH="root with spaces=1:$LEAN_PATH"
            unset HOST_ONLY
            exec "$@"
        ''')
        self.tool("lean", '''
            test "$LEAN_PATH" = "root with spaces=1:host"
            test -z "$HOST_ONLY$SILMARIL_FIXTURE_ENV"
            echo "lean $*"
            test -z "$FAIL_LEAN"
        ''')
        (self.root / "driver.py").write_text('''
import os, runpy, subprocess
assert os.environ["HOST_ONLY"] == "yes" and os.environ["LEAN_PATH"] == "host"
intake = runpy.run_path("tests/languages/python/source-scope/check_intake.py")
subprocess.run(["lean", "generated"], env=intake["lake_environment"](), check=True)
''')

    def tool(self, name, body):
        path = self.root / name
        path.write_text("#!/bin/sh -e\n" + body)
        path.chmod(0o755)

    def check(self, **settings):
        # Keep the real check and recursive make; replace the expensive recipes.
        plan = '''
override CHECK_GROUPS := fixtures
override strict-prebuild :=
fixtures:
\t$(fixture-env) lean direct
\tLAKE="$(LAKE)" python3 -I driver.py
'''
        (self.root / "Makefile").write_text((ROOT / "Makefile").read_text() + plan)
        return subprocess.run(["make", "-s", "check", "CHECK_JOBS=8",
                               "CHECK_TARGETS=Silmaril", "LAKE=custom-lake"], cwd=self.root,
                              env=dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}",
                                       HOST_ONLY="yes", LEAN_PATH="host", **settings),
                              text=True, capture_output=True)

    def test_one_setup_only_for_lean(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["setup", "lean direct", "lean generated"])

    def test_setup_and_worker_failures_stop_the_group(self):
        for failure, expected in [("FAIL_SETUP", ["setup"]), ("FAIL_LEAN", ["setup", "lean direct"])]:
            with self.subTest(failure=failure):
                result = self.check(**{failure: "yes"})
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout.splitlines(), expected)

    def test_x86_dependency_audits(self):
        self.tool("custom-lake", '''
            test "$1" = env
            shift
            export LEAN_PATH=standalone
            exec "$@"
        ''')
        self.tool("lean", '''
            test -z "$SILMARIL_FIXTURE_ENV"
            test "$LEAN_PATH" = "$EXPECTED_PATH"
            test "$1 $2" = "-DautoImplicit=false -DwarningAsError=true"
            grep -q "#print axioms $THEOREM" "$3"
            echo "$AUDIT"
            exit "$STATUS"
        ''')
        snapshot = self.root / "lake.json"
        snapshot.write_text('[{"LEAN_PATH":"shared"},[]]')
        manifest = "'Silmaril.Logic.ACL2.X86Run.manifestCallsAgree' depends on axioms: [propext]"
        for script, theorem, audit in [("check_dependencies.py", "manifestCallsAgree", manifest),
                                       ("check_frontier_dependencies.py", "auditedRootsAgree", "frontier")]:
            command = [sys.executable, "-B", ROOT / "tools/acl2-x86isa" / script, "--lean"]
            for shared in (False, True):
                with self.subTest(script=script, shared=shared):
                    env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", LAKE="custom-lake",
                               SILMARIL_FIXTURE_ENV=str(snapshot) if shared else "",
                               EXPECTED_PATH="shared" if shared else "standalone", THEOREM=theorem,
                               AUDIT=audit, STATUS="0")
                    result = subprocess.run(command, env=env, text=True, capture_output=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.splitlines()[0], audit)
                    failed = subprocess.run(command, env=dict(env, STATUS="19"), capture_output=True)
                    self.assertNotEqual(failed.returncode, 0)
                    if audit == manifest:
                        bad = subprocess.run(command, env=dict(env, AUDIT="unexpected"), capture_output=True)
                        self.assertIn(b"unexpected Lean axiom audit result", bad.stderr)
                        self.assertNotEqual(bad.returncode, 0)

    def test_acp_source_keeps_strict_build_and_passes_pinned_input(self):
        self.tool("custom-lake", '''
            test "$1 $2" = "build --wfail"
            test "$#" = 9
            touch "$BUILT"
        ''')
        self.tool("lean", '''
            test -f "$BUILT"
            test "$LEAN_PATH" = shared
            test "$1 $2" = "-DautoImplicit=false -DwarningAsError=true"
            test "${3##*/}" = ACP_SB.lean
            test "$(cat "$SILMARIL_ACP_SB_SOURCE")" = staged
            exit 19
        ''')
        snapshot = self.root / "lake.json"
        snapshot.write_text('[{"LEAN_PATH":"shared"},[]]')
        fixtures = ROOT / "tests/semantics"
        acp = runpy.run_path(str(fixtures / "tla-acp-source-acceptance/check.py"))
        staging = runpy.run_path(str(fixtures / "tla-parser/check.py"))

        def download(url, path, digest):
            self.assertEqual(url, f"{staging['RAW']}/{acp['ACP_SB']}")
            self.assertEqual(digest, staging["UPSTREAM"][acp["ACP_SB"]])
            path.write_text("staged")

        with patch("runpy.run_path", return_value=dict(staging, download=download)), patch.dict(
            os.environ, PATH=f"{self.root}:{os.environ['PATH']}", LAKE="custom-lake",
            SILMARIL_FIXTURE_ENV=str(snapshot), BUILT=str(self.root / "built"),
        ), self.assertRaises(subprocess.CalledProcessError) as failure:
            acp["main"]()
        self.assertEqual(failure.exception.returncode, 19)

    def test_pinned_leaf_launcher(self):
        self.tool("custom-lake", '''
            test "$LAKE" = custom-lake
            echo "lake $*"
            if [ "$1" = build ]; then exit 17; fi
        ''')
        self.tool("lean", '''
            test -z "$SILMARIL_FIXTURE_ENV$SILMARIL_LEAF_LAKE"
            echo "$LEAN_PATH|$SILMARIL_REPLAY_MODULE|$*"
            exit 19
        ''')
        snapshot = self.root / "lake.json"
        snapshot.write_text('[{"LEAN_PATH":"workspace:toolchain"},[]]')
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}",
                   SILMARIL_FIXTURE_ENV=str(snapshot), SILMARIL_LEAF_LAKE="custom-lake",
                   LAKE=str(ROOT / "tools/sqlite-leaf-lake.py"), SILMARIL_REPLAY_MODULE="Test",
                   LEAN_PATH="scratch dir")
        build = subprocess.run([env["LAKE"], "build", "--wfail", "proof"], env=env,
                               text=True, capture_output=True)
        self.assertEqual(build.returncode, 17, build.stderr)
        self.assertEqual(build.stdout, "lake build --wfail proof\n")
        other = subprocess.run([env["LAKE"], "env", "sh", "-c", "exit 1"], env=env,
                               text=True, capture_output=True)
        self.assertEqual(other.returncode, 0, other.stderr)
        self.assertEqual(other.stdout, "lake env sh -c exit 1\n")
        replay = subprocess.run([env["LAKE"], "env", "lean", "-DwarningAsError=true", "Replay.lean"],
                                env=env, text=True, capture_output=True)
        self.assertEqual(replay.returncode, 19, replay.stderr)
        self.assertEqual(replay.stdout, "workspace:toolchain:scratch dir|Test|-DwarningAsError=true Replay.lean\n")

        del env["LEAN_PATH"]
        shell = subprocess.run([env["LAKE"], "env", "bash", "-euc", """
            test "$LAKE" = custom-lake
            export LEAN_PATH="$1:$LEAN_PATH"
            exec lean "$2"
        """, "replay", "scratch dir", "Replay.lean"], env=env, text=True, capture_output=True)
        self.assertEqual(shell.returncode, 19, shell.stderr)
        self.assertEqual(shell.stdout, "scratch dir:workspace:toolchain|Test|Replay.lean\n")

    def test_leaf_setup_only_in_prebuilt_groups_without_a_custom_path(self):
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("SILMARIL_FIXTURE_ENV", None)

        def plan(*args):
            return subprocess.check_output(
                ["make", "-n", "check-integrations-leaf", "check-integrations-leaf-tail",
                 "check-integrations-tools", "check-runtime-formats", "check-integrations-lemon-wasm",
                 "CHECK_JOBS=8", "CHECK_TARGETS=Silmaril $(SQLITE_LEMON_LOGICAL_TARGET)",
                 *args], cwd=ROOT, env=env, text=True)

        shared = ("CHECK_GROUP_BUILD=:", "SILMARIL_FIXTURE_ENV=snapshot")
        self.assertEqual(plan(*shared).count("sqlite-leaf-lake.py"), 11)
        for args in [(), (shared[0],), (shared[1],), (*shared, "LEAN_PATH=custom"), (*shared, "LEAN_PATH=")]:
            self.assertNotIn("sqlite-leaf-lake.py", plan(*args))

    def test_nested_checks_reuse_their_strict_prebuild(self):
        def plan(*args):
            output = subprocess.check_output(["make", "--no-print-directory", *args], cwd=ROOT, text=True)
            return output.replace("\\\n", " ").splitlines()

        scope = "CHECK_TARGETS=elf-pages sqlelf-pages +Silmaril.Formats.DatetimeInterop.Thms"
        goals = ("datetime-interop-check", "elf-check", "sqlelf-check")
        standalone = plan("-n", "LAKE=lake", *goals)
        builds = [line.split()[3:] for line in standalone if line.startswith("lake build --wfail ")]
        self.assertEqual(len(builds), len(goals))
        for jobs in (2, 4, 8):
            prebuild = plan("-s", "check-prebuild", "LAKE=echo", scope, f"CHECK_JOBS={jobs}")[0]
            self.assertEqual(prebuild.split()[:3], ["echo", "build", "--wfail"])
            self.assertCountEqual(prebuild.split()[3:], [t for build in builds for t in build])
        grouped = plan("-n", "LAKE=lake", "CHECK_GROUP_BUILD=:", *goals)
        self.assertEqual(grouped, [line.replace("lake build --wfail ", ": ") for line in standalone])
