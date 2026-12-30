"""Check the prebuilt fixture recipes without requiring Lake or Lean."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
BATCH = "tools/fixture-batch.py"


class FixtureBatchTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "tools").mkdir()
        for name in ("Makefile", BATCH, "tools/fixture-env.py"):
            shutil.copy2(ROOT / name, self.root / name)
        (self.root / "lake.json").write_text('[{"LEAN_PATH":"from Lake"},[]]')

    def tool(self, name, body):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh -e\n" + body)
        path.chmod(0o755)

    def check(self, targets, *, jobs=8, build=":", dry=False, goal="check-runtime-cerberus"):
        return subprocess.run(
            ["make", "-n" if dry else "-s", goal, f"CHECK_JOBS={jobs}",
             f"CHECK_GROUP_BUILD={build}", "CHECK_TARGETS=" + targets], cwd=self.root,
            env=dict(os.environ, LC_ALL="C", PATH=f"{self.root}:{os.environ['PATH']}", LEAN_PATH="host",
                     SILMARIL_FIXTURE_ENV=str(self.root / "lake.json")),
            capture_output=True, text=True, timeout=15,
        )

    def test_only_prebuilt_multi_fixture_recipes_use_runner(self):
        for plan in (self.check("CerberusTests", build="lake build --wfail", dry=True),
                     self.check("+tests.cerberus.ShiftRuntime", dry=True)):
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertIn("--run", plan.stdout)
            self.assertNotIn(BATCH, plan.stdout)
        plan = self.check("CerberusTests", dry=True)
        self.assertEqual(plan.returncode, 0, plan.stderr)
        self.assertEqual(plan.stdout.count(BATCH), 4)

    def test_only_wide_checks_overlap(self):
        self.tool("lean", '''
            case "$3" in
                */NullPointerEquality.lean)
                    if [ "$CHECK_JOBS" = 8 ]; then
                        for i in $(seq 1 500); do
                            if test -f sibling; then break; fi
                            sleep 0.01
                        done
                        test -f sibling
                    fi
                    exit 19;;
                */BitwiseRuntime.lean) touch sibling;;
            esac
        ''')
        scope = "+tests.cerberus.NullPointerEquality +tests.cerberus.BitwiseRuntime"
        for jobs in (7, 8):
            result = self.check(scope, jobs=jobs)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 19", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)

    def test_empty_batch_and_signal_are_failures(self):
        self.tool("killed", 'kill -TERM "$$"')
        for args, status in [([], 1), (["--"], 1), (["--", "./killed"], 143)]:
            result = subprocess.run([sys.executable, "-IS", BATCH, *args], cwd=self.root,
                                    capture_output=True)
            self.assertEqual(result.returncode, status)

    def test_selected_lean_failure_stops_before_next_wave(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            test "$1 $2" = "-DwarningAsError=true --run"
            echo "$3"
            case "$3" in
                */ShiftRuntime.lean) echo rejected >&2; exit 17;;
                */CjsonPredicateContext.lean) touch unexpected;;
            esac
        ''')
        result = self.check("CerberusTests")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("rejected", result.stderr)
        names = ("NullPointerEquality", "BitwiseRuntime", "MemberRuntime", "ShiftRuntime")
        self.assertEqual(result.stdout.splitlines(), [f"tests/cerberus/{n}.lean" for n in names])
        self.assertFalse((self.root / "unexpected").exists())

    def test_native_failure_stops_before_host_comparisons(self):
        for name in ("context", "machine"):
            self.tool(f".lake/build/bin/ci_cjson_array_item_{name}", f'''
                test "$LEAN_PATH" = host
                echo {name}
                if [ {name} = machine ]; then exit 23; fi
            ''')
        result = self.check("ci_cjson_array_item_machine ci_cjson_array_item_context")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), ["context", "machine"])
        self.assertIn("Error 23", result.stderr)
        self.assertNotIn("check_cjson", result.stderr)

    def test_quint_preserves_gates_flags_and_order(self):
        (self.root / "tests/semantics/tla-quint").mkdir(parents=True)
        self.tool("sha256sum", 'echo "$@"')
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            test "$1 $2" = "-DautoImplicit=false -DwarningAsError=true"
            shift 2
            echo "$@"
            if test "$1" = --run; then touch imported; else test -f imported; fi
        ''')
        suites = ("Temporal", "ServiceCycle", "ServiceCycleApply", "ServiceCycleSpecApply",
                  "CallSpec", "CallSpecFair", "CallFair", "SqliteFileCommit")
        for jobs in (4, 8):
            result = self.check("Silmaril", jobs=jobs, goal="tla-import-check")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                "-c SHA256SUMS", "-c CallFair.sha256", "--run tests/semantics/tla-quint/Import.lean",
                *(f"tests/semantics/tla-quint/{suite}.lean" for suite in suites),
            ])
            (self.root / "imported").unlink()

    def test_quint_first_wave_failure_stops_second_wave(self):
        (self.root / "tests/semantics/tla-quint").mkdir(parents=True)
        self.tool("sha256sum", ":")
        self.tool("lean", '''
            case "$3" in
                --run) exit 0;;
                */Temporal.lean) exit 17;;
                */ServiceCycleSpecApply.lean) touch sibling;;
                */CallSpec.lean) touch unexpected;;
            esac
        ''')
        result = self.check("Silmaril", goal="tla-import-check")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Error 17", result.stderr)
        self.assertTrue((self.root / "sibling").exists())
        self.assertFalse((self.root / "unexpected").exists())

    def test_quint_dry_run_lake_placeholder_is_not_a_prebuild(self):
        plan = subprocess.check_output(
            ["make", "-ns", "LAKE=:", "CHECK_JOBS=8", "tla-import-check"],
            cwd=self.root, text=True,
        )
        self.assertIn(": build --wfail", plan)
        self.assertIn("for suite in Temporal", plan)
        self.assertNotIn(BATCH, plan)

    def test_sqlite_formats_require_complete_prebuilt_selection(self):
        goal = "check-runtime-formats"
        targets = ("sqlite_lean sqlite_image_lean sqlite_vacuum_lean "
                   "+Silmaril.Formats.Sqlite.VirtualTable.Backed.Thms "
                   "+Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms")
        direct = self.check(targets, goal=goal, dry=True, build=": build --wfail")
        self.assertEqual(direct.returncode, 0, direct.stderr)
        self.assertEqual(direct.stdout.count(": build --wfail"), 3)
        self.assertNotIn(BATCH, direct.stdout)
        for target in targets.split():
            plan = self.check(targets.replace(target, ""), goal=goal, dry=True)
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertNotIn(BATCH, plan.stdout)
            self.assertEqual(len(plan.stdout.splitlines()), 4)

    def test_sqlite_formats_keep_order_and_propagate_failures(self):
        targets = ("sqlite_lean sqlite_write_profile_tests sqlite_vacuum_lean "
                   "+Silmaril.Formats.Sqlite.VirtualTable.Backed.Thms "
                   "+Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms")
        directory = self.root / "tests/formats/sqlite-shell"
        directory.mkdir(parents=True)
        (directory / "check.py").write_text(
            'import os, sys\n'
            'assert sys.flags.isolated and os.environ["LEAN_PATH"] == "host"\n'
            'name = "writer" if sys.argv[1:] == ["--writer"] else "shell"\n'
            'print(name)\n'
            'if os.environ["FAIL_AT"] == name: sys.exit(31)\n')
        names = ["shell", "writer", "vacuum", "virtual-table", "split-leaf"]
        for name in names[2:]:
            self.tool(f"tests/formats/sqlite-{name}/run.sh", f'''
                test "$LEAN_PATH" = host
                echo {name}
                if test "$FAIL_AT" = {name}; then exit 31; fi
                if test {name} = split-leaf; then touch finished; fi
            ''')
        for jobs in (7, 8):
            for fail in ["", *names]:
                (self.root / "finished").unlink(missing_ok=True)
                with self.subTest(jobs=jobs, fail=fail), patch.dict(os.environ, FAIL_AT=fail):
                    result = self.check(targets, jobs=jobs, goal="check-runtime-formats")
                    if fail:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("Error 31", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                    expected = names[:names.index(fail) + 1] if fail else names
                    self.assertEqual(result.stdout.splitlines(), expected)
                    finished = not fail or (jobs == 8 and fail != "split-leaf")
                    self.assertEqual((self.root / "finished").exists(), finished)

    def test_format_series_keep_each_command_and_report_in_order(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            echo "$*"
        ''')
        targets = ("+Silmaril.Formats.Cbor.Drisl.Debug.Text.Thms +Silmaril.Formats.Dasl.Car.Thms "
                   "+Silmaril.ProofFormats.DaslSyntax.Database.Examples.Thms "
                   "+Silmaril.Formats.PER.EGraph.Thms +Silmaril.Formats.Dasl.EGraph.Thms")
        for jobs in (4, 8):
            result = self.check(targets, jobs=jobs, goal="check-runtime-formats")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                "-DwarningAsError=true --run tests/formats/DrislDebug.lean",
                "-DautoImplicit=false -DwarningAsError=true tests/formats/Car.lean",
                "-DwarningAsError=true tests/formats/DaslDatabase.lean",
                "-DwarningAsError=true --run tests/formats/GuardedEGraph.lean",
                "-DwarningAsError=true --run tests/formats/DaslEGraphBridge.lean",
            ])

    def test_format_failure_joins_wave_and_stops_before_profiles(self):
        self.tool("lean", '''
            case "$*" in
                *DrislDebug.lean) echo rejected >&2; exit 29;;
                *DaslDatabase.lean) touch sibling;;
                *DaslIndexSequence.lean|*EGraph*.lean) touch unexpected;;
            esac
        ''')
        targets = ("+Silmaril.Formats.Cbor.Drisl.Debug.Text.Thms +Silmaril.Formats.Dasl.Car.Thms "
                   "+Silmaril.Containers.Adapter.Examples.Thms "
                   "+Silmaril.ProofFormats.DaslSyntax.Database.Examples.Thms "
                   "+Silmaril.Formats.Dasl.IndexSequence.Thms +Silmaril.Formats.PER.EGraph.Thms")
        for jobs in (7, 8):
            result = self.check(targets, jobs=jobs, goal="check-runtime-formats")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 29", result.stderr)
            self.assertIn("rejected", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)
            self.assertFalse((self.root / "unexpected").exists())

    def test_operational_series_keep_scoped_flags_and_order(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            echo "$*"
        ''')
        targets = ("+Silmaril.Wasm.Execution.Core.Entry.Program.Versions.Thms "
                   "+Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms "
                   "+Silmaril.Wasm.Institution.Operational.MemoryGrow.Native.Thms "
                   "+Silmaril.Logic.Operational.SOS.Marked.Policy.Thms "
                   "+Silmaril.Semantics.Operational.Determinism.Fuel.Thms")
        for jobs in (4, 8):
            plan = self.check(targets, jobs=jobs, dry=True, goal="check-integrations-operational")
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertEqual(plan.stdout.count(BATCH), 2)
            result = self.check(targets, jobs=jobs, goal="check-integrations-operational")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                "-DwarningAsError=true tests/wasm/operational-program/Version.lean",
                "-DwarningAsError=true tests/wasm/intrinsic-machine/Regression.lean",
                "-DautoImplicit=false -DwarningAsError=true tests/wasm/memory32-grow-sos/Regression.lean",
                "-DautoImplicit=false -DwarningAsError=true tests/semantics/sos/Regression.lean",
                "-DautoImplicit=false -DwarningAsError=true --run tests/semantics/sos-marked/Regression.lean",
                "-DwarningAsError=true tests/semantics/operational-determinism/Regression.lean",
            ])

    def test_entry_failure_stops_before_next_wave_and_policy(self):
        self.tool("lean", '''
            case "$*" in
                *module-entry/Regression.lean) exit 31;;
                *LiveLift.lean) touch sibling;;
                *Observation.lean|*operational-policy/Regression.lean) touch unexpected;;
            esac
        ''')
        for jobs in (7, 8):
            result = self.check("Silmaril", jobs=jobs, goal="check-integrations-operational")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 31", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)
            self.assertFalse((self.root / "unexpected").exists())

    def test_ssa_series_preserve_scoped_order_and_flags(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            echo "$*"
        ''')
        targets = ("+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms "
                   "+Silmaril.SSA.Isotope.LetParIter.Refinement.Thms "
                   "+Silmaril.Wasm.Profiles.Syntax.Components.Thms "
                   "+Silmaril.Wasm.Component.IntrinsicWiring.Lift.Observation.Thms "
                   "+Silmaril.Wasm.Component.Reference.DirectLift.Thms")
        for jobs in (4, 8):
            plan = self.check(targets, jobs=jobs, dry=True, goal="check-integrations-ssa")
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertEqual(plan.stdout.count(BATCH), 3)
            result = self.check(targets, jobs=jobs, goal="check-integrations-ssa")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                "-DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterPureStructuralLaws.lean",
                "-DautoImplicit=false -DwarningAsError=true tests/ssa/LetParIterRefinement.lean",
                "-DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterStructuralLaws.lean",
                "-DwarningAsError=true tests/wasm/profiles/ComponentSyntax.lean",
                "-DwarningAsError=true tests/wasm/inductive-component/Regression.lean",
                "-DwarningAsError=true tests/wasm/inductive-component/Exposure.lean",
                "-DwarningAsError=true tests/wasm/inductive-component/DirectLift.lean",
            ])

    def test_component_failure_stops_before_lift(self):
        self.tool("lean", '''
            case "$*" in
                *LimeFunctionPorts.lean) exit 37;;
                *ComponentSyntax.lean) touch sibling;;
                *Exposure.lean|*DirectLift.lean) touch unexpected;;
            esac
        ''')
        for jobs in (7, 8):
            result = self.check("Silmaril", jobs=jobs, goal="check-integrations-ssa")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 37", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)
            self.assertFalse((self.root / "unexpected").exists())

    def test_python_closure_drivers_stay_on_host_after_lean(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            test "$1 $2" = "-DautoImplicit=false -DwarningAsError=true"
            touch ready
        ''')
        directory = self.root / "tests/languages/python/closure-compiler"
        directory.mkdir(parents=True)
        drivers = ["check_runs.py", "check_freevars.py", "check_cellvars.py"]
        for name in drivers:
            (directory / name).write_text(
                'import os, sys\nfrom pathlib import Path\n'
                'assert sys.flags.isolated and Path("ready").exists()\n'
                'assert os.environ["LEAN_PATH"] == "host" and os.environ["LAKE"]\n'
                'assert Path(os.environ["SILMARIL_FIXTURE_ENV"]).is_file()\n'
                'print(Path(__file__).name)\n'
            )
        target = "+Silmaril.Languages.Python.Compile.Closure.Run.Thms"
        for jobs in (4, 8):
            result = self.check(target, jobs=jobs, goal="check-integrations-python")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), drivers)
            (self.root / "ready").unlink()
        self.tool("lean", "exit 41")
        result = self.check(target, goal="check-integrations-python")
        self.assertIn("Error 41", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_multipart_replay_keeps_host_environment_order_and_emitter_error(self):
        directory = self.root / "scripts/multipart-jsonl"
        directory.mkdir(parents=True)
        for name, status in (("check.py", 0), ("check-emitter.py", 37)):
            (directory / name).write_text(
                'import os, sys\n'
                'from pathlib import Path\n'
                'assert sys.flags.isolated and len(sys.argv) == 1\n'
                'assert os.environ["LEAN_PATH"] == "host" and os.environ["LAKE"]\n'
                'assert Path(os.environ["SILMARIL_FIXTURE_ENV"]).is_file()\n'
                'print(Path(__file__).name)\n'
                f'raise SystemExit({status})\n'
            )
        result = self.check("Silmaril", goal="multipart-jsonl-replay")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Error 37", result.stderr)
        self.assertEqual(result.stdout.splitlines(), ["check.py", "check-emitter.py"])

    def test_multipart_replay_batches_only_wide_prebuilt_checks(self):
        directory = self.root / "scripts/multipart-jsonl"
        directory.mkdir(parents=True)
        (directory / "check.py").write_text('raise SystemExit(39)')
        (directory / "check-emitter.py").write_text('open("sibling", "w").close()')
        for jobs, build in ((8, "lake build --wfail"), (7, ":"), (8, ":")):
            with self.subTest(jobs=jobs, build=build):
                result = self.check("Silmaril", jobs=jobs, build=build, goal="multipart-jsonl-replay")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Error 39", result.stderr)
                self.assertEqual((self.root / "sibling").exists(), jobs == 8 and build == ":")

    def test_python_seeded_failure_stops_before_return_checks(self):
        target = "+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms"
        goal = "check-integrations-python-functions"
        directory = self.root / "tests/languages/python/source-module-entry"
        directory.mkdir(parents=True)
        (directory / "check_keyword_default.py").write_text("raise SystemExit(43)")
        (directory / "check_return_local_call.py").write_text('open("unexpected", "w").close()')
        (self.root / "scripts").mkdir()
        for name in ("division-call-transport", "finite-numeric-equality", "mixed-finite-addition"):
            (self.root / f"scripts/check-python-{name}.py").write_text('open("sibling", "w").close()')
        for jobs in (7, 8):
            result = self.check(target, jobs=jobs, goal=goal)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 43", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)
            self.assertFalse((self.root / "unexpected").exists())
        plan = self.check(target, build=": build --wfail", dry=True, goal=goal)
        self.assertEqual(plan.returncode, 0, plan.stderr)
        self.assertNotIn(BATCH, plan.stdout)
        self.assertEqual(plan.stdout.count(": build --wfail"), 2)

    @patch.dict(os.environ, MAKELEVEL="1", CHECK_SOURCE_SET="proof")
    def test_core_series_keep_scoped_order_and_run_flags(self):
        self.tool("lean", '''
            test "$LEAN_PATH" = "from Lake"
            test "$1 $2" = "-DautoImplicit=false -DwarningAsError=true"
            shift 2
            echo "$*"
        ''')
        targets = ("+Silmaril.Servers.Redis.Trace.Typed.Thms +Silmaril.Numeric.TimeZone.Thms "
                   "+Silmaril.Project.Registry.IR.Defs +Silmaril.SSA.SeaOfNodes.Pure.Defs "
                   "+Silmaril.SSA.Isotope.LambdaSSA.Thms")
        for jobs in (4, 8):
            plan = self.check(targets, jobs=jobs, dry=True, goal="check-runtime-core")
            self.assertEqual(plan.returncode, 0, plan.stderr)
            self.assertEqual(plan.stdout.count(BATCH), 4)
            result = self.check(targets, jobs=jobs, goal="check-runtime-core")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                "--run tools/redis-trace/Demo.lean",
                "--run tools/redis-trace/TypedDemo.lean",
                "tests/numeric/datetime-falsehoods/Policy.lean",
                "tests/numeric/daylight-saving/Regression.lean",
                "tests/ssa/IRRegistry.lean",
                "tests/ssa/SeaOfNodesPure.lean",
                "tests/ssa/LambdaSSAEffectfulReplacement.lean",
                "tests/ssa/LambdaSSANeutralPacking.lean",
                "tests/ssa/LambdaSSAPaperImports.lean",
                "tests/ssa/LambdaSSAUnaryReturn.lean",
            ])

    def test_binaryen_build_and_both_readers_are_required(self):
        here = 'tests/wasm/binaryen-intrinsic'
        (self.root / here).mkdir(parents=True)
        shutil.copy2(ROOT / here / 'check.sh', self.root / here)
        self.tool('lake', '''
            echo "lake $*"
            if [ "$1" = build ] && [ "$FAIL" = build ]; then exit 31; fi
        ''')
        self.tool('lean', '''
            test "$LEAN_PATH" = "from Lake"
            test -z "$SILMARIL_FIXTURE_ENV"
            echo "lean $*"
            touch "${2##*/}"
            if [ "$FAIL" = "${2##*/}" ]; then exit 32; fi
        ''')
        build = ('lake build --wfail +Silmaril.Wasm.Binaryen.Intrinsic.Observations.Thms '
                 '+Silmaril.Wasm.Binary.Core.Decode +Silmaril.Wasm.Validation.Check.Validate')
        readers = [f'lean -DwarningAsError=true {here}/{name}.lean' for name in ('Observers', 'Regression')]
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", LAKE='lake', BINARYEN_BIN='', FAIL='',
                   CHECK_JOBS='8', SILMARIL_FIXTURE_ENV=str(self.root / 'lake.json'))

        def run(**changes):
            return subprocess.run(['bash', f'{here}/check.sh'], cwd=self.root, env={**env, **changes},
                                  capture_output=True, text=True, timeout=15)

        for failure, status, expected in [('build', 31, []), ('Observers.lean', 32, readers[:1]),
                                          ('Regression.lean', 32, readers), ('', 0, readers)]:
            with self.subTest(failure=failure):
                result = run(FAIL=failure)
                self.assertEqual(result.returncode, status, result.stderr)
                self.assertEqual(result.stdout.splitlines(), [build, *expected])
                for name in ('Observers.lean', 'Regression.lean'):
                    marker = self.root / name
                    self.assertEqual(marker.exists(), failure != 'build')
                    marker.unlink(missing_ok=True)
        narrow = run(CHECK_JOBS='7', FAIL='Observers.lean')
        self.assertEqual(narrow.returncode, 32, narrow.stderr)
        self.assertFalse((self.root / 'Regression.lean').exists())
        standalone = run(SILMARIL_FIXTURE_ENV='')
        self.assertEqual(standalone.returncode, 0, standalone.stderr)
        self.assertEqual(standalone.stdout.splitlines(), [build, *('lake env ' + r for r in readers)])
        self.tool('wasm-as', 'echo wrong-version')
        oracle = run(BINARYEN_BIN=str(self.root))
        self.assertNotEqual(oracle.returncode, 0)
        self.assertEqual(oracle.stdout.splitlines(), [build, 'lake env ' + readers[0]])

    def test_wasm_failure_stops_before_second_wave_and_binaryen(self):
        self.tool("lean", '''
            case "$*" in
                *operational-determinism/Regression.lean) exit 47;;
                *OpSem.lean) touch sibling;;
                *Call.lean|*memory-profile/Regression.lean) touch unexpected;;
            esac
        ''')
        self.tool("tests/wasm/binaryen-intrinsic/check.sh", "touch unexpected")
        targets = "Silmaril +Silmaril.Wasm.Execution.Core.MemoryProfile.Thms"
        for jobs in (7, 8):
            result = self.check(targets, jobs=jobs, goal="check-integrations-lemon-wasm")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Error 47", result.stderr)
            self.assertEqual((self.root / "sibling").exists(), jobs == 8)
            self.assertFalse((self.root / "unexpected").exists())
