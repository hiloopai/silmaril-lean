import importlib.util
import os
import re
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_targets", HERE / "ci-targets.py")
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)

# The original scoped list that exceeded the prove client's argv limit.
PR942 = (HERE / "testdata" / "ci-targets-942.txt").read_text().split()


class ProofSourceTests(unittest.TestCase):
    target = "+Silmaril.SSA.Example.Thms"

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True).strip()

    def setUp(self):
        self.enterContext(chdir(self.enterContext(tempfile.TemporaryDirectory())))
        self.git("init", "-q")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.org")
        self.git("config", "commit.gpgsign", "false")
        self.write("scripts/input.py")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.git("commit", "--allow-empty", "-qm", "topic")
        self.enterContext(patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request",
                                     GITHUB_BASE_REF="main", GITHUB_REF="refs/pull/1/merge"))
        self.write("Silmaril/SSA/Example/Thms.lean")

    def write(self, path):
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        Path(path).write_text("fixture")

    def merge(self):
        self.git("add", "-A")
        sha = self.git("commit-tree", self.git("write-tree"), "-p", "HEAD^", "-p", "HEAD",
                       "-m", "merge")
        self.git("reset", "-q", "--hard", sha)
        os.environ["GITHUB_SHA"] = sha

    def test_requires_clean_pr_merge_and_disjoint_consumers(self):
        self.write("docs/ssa/example/names.tsv")
        self.write("tests/ssa/example/Client.lean")
        self.merge()
        self.assertTrue(ci.isolated_proof_pr([self.target]))
        for extra in ("Silmaril", "cexplorer-export", "+Silmaril.Logic.ACL2.Tests", "+Silmaril.X86.ABI",
                      "+Silmaril.Elf.Corpus.SqliteBuildQueries.Thms", "wasm-opt"):
            self.assertFalse(ci.isolated_proof_pr([self.target, extra]))
        for env in ({"GITHUB_EVENT_NAME": "push"}, {"GITHUB_SHA": "0" * 40},
                    {"GITHUB_BASE_REF": "topic"}, {"GITHUB_REF": "refs/heads/main"}):
            with patch.dict(os.environ, env):
                self.assertFalse(ci.isolated_proof_pr([self.target]))
        self.write("untracked")
        self.assertFalse(ci.isolated_proof_pr([self.target]))
        Path("untracked").unlink()
        Path(".git/shallow").write_text(os.environ["GITHUB_SHA"] + "\n")
        self.assertFalse(ci.isolated_proof_pr([self.target]))

    def test_scope_excluded_input_still_counts(self):
        self.write("scripts/new-check.py")
        self.merge()
        self.assertFalse(ci.isolated_proof_pr([self.target]))

    def test_logic_proof_and_guide(self):
        Path("Silmaril/SSA/Example/Thms.lean").unlink()
        self.write("Silmaril/Proofs/Logic/Lem/Example.lean")
        self.write("docs/projects/logic/lem-example.md")
        self.merge()
        self.assertTrue(ci.isolated_proof_pr(["+Silmaril.Logic.Lem.Example.Thms"]))

    def test_renamed_input_keeps_both_paths(self):
        Path("scripts/input.py").rename("Silmaril/SSA/Example/Defs.lean")
        self.merge()
        self.assertFalse(ci.isolated_proof_pr([self.target]))

    def test_symlink_is_not_an_ordinary_proof(self):
        Path("Silmaril/SSA/Example/Defs.lean").symlink_to("Thms.lean")
        self.merge()
        self.assertFalse(ci.isolated_proof_pr([self.target]))

    def test_hdd_build_and_kernel_command_travel_together(self):
        self.merge()
        targets = [self.target, "+Silmaril.SSA.Other.Thms"]
        for unaffected in (False, True):
            with patch.object(ci, "hdd_unaffected", return_value=unaffected):
                command, build = ci.prove_plan(targets)
            self.assertIn(ci.PROOF_SOURCE_MAKEFILE, command)
            self.assertEqual(ci.HDD_KERNEL_CHECK in command, not unaffected)
            self.assertEqual(list(build), targets if unaffected else [*targets, ci.HDD_KERNEL_TARGET])
        with patch.object(ci, "hdd_unaffected", side_effect=AssertionError):
            for other in ("Silmaril", ci.HDD_KERNEL_TARGET):
                command, build = ci.prove_plan([self.target, other])
                self.assertEqual(command, ci.PROVE_CHECK_COMMAND)
                self.assertEqual(build.count(ci.HDD_KERNEL_TARGET), 1)

    def test_hdd_requires_verified_generator_and_positive_dependency_evidence(self):
        self.assertFalse(ci.hdd_unaffected(self.target))
        self.write("Silmaril/Machine/HDD/Thms.lean")
        ids = "\n".join(ci.HDD_GENERATOR.values()) + "\n"
        for response in ("", self.target + " " + ci.HDD_KERNEL_TARGET, "unknown",
                         subprocess.TimeoutExpired("scope", 2), FileNotFoundError(), self.target):
            with patch("subprocess.check_output", side_effect=[ids, response]) as run:
                self.assertEqual(ci.hdd_unaffected(self.target), response == self.target)
                self.assertEqual(run.call_args.args[0][-2:], [ci.HDD_KERNEL_TARGET, self.target])
        with patch("subprocess.check_output", return_value="changed") as run:
            self.assertFalse(ci.hdd_unaffected(self.target))
            run.assert_called_once()

    @unittest.skipUnless(shutil.which("cov-lake-cache"), "Lake scope tool not installed")
    def test_hdd_scope_detects_a_transitive_proof_dependency(self):
        for name in ("lake-manifest.json", "lean-toolchain"):
            shutil.copy(HERE.parent / name, name)
        Path("lakefile.toml").write_text(
            'name = "silmaril"\n[[lean_lib]]\nname = "Silmaril"\nglobs = ["Silmaril.*"]\n')
        for module, imports in (
            ("Machine/HDD/Thms", "public import Silmaril.Prelude.Middle"),
            ("Prelude/Middle", "import Silmaril.SSA.Example.Thms"),
            ("SSA/Example/Thms", ""), ("SSA/Other", ""),
        ):
            path = Path(f"Silmaril/{module}.lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"module\n{imports}\n")
        self.git("add", ".")
        self.git("commit", "-qm", "import graph")
        pin = {"scripts/input.py": self.git("rev-parse", "HEAD:scripts/input.py")}
        with patch.object(ci, "HDD_GENERATOR", pin):
            for module, unaffected in (("Other", True), ("Example/Thms", False)):
                Path(f"Silmaril/SSA/{module}.lean").write_text("module\n-- edit\n")
                self.git("commit", "-qam", "edit")
                target = "+Silmaril.SSA." + module.replace("/", ".")
                self.assertEqual(ci.hdd_unaffected(target), unaffected)


class ChunkTests(unittest.TestCase):
    def test_empty_and_short_lists(self):
        self.assertEqual(list(ci.chunks([])), [])
        self.assertEqual(list(ci.chunks(["+Example", "tool"])), ["+Example tool"])

    def test_exact_limit_and_split_at_target(self):
        self.assertEqual(list(ci.chunks(["abc", "de", "f"], limit=6)), ["abc de", "f"])

    def test_utf8_bytes_counted(self):
        self.assertEqual(list(ci.chunks(["é", "x"], limit=3)), ["é", "x"])
        with self.assertRaises(ValueError):
            list(ci.chunks(["éé"], limit=3))

    def test_cli_reconstructs_oversized_scope_in_bash(self):
        source = " ".join(PR942)
        self.assertGreater(len(source), ci.LIMIT)
        transported = subprocess.check_output(
            [sys.executable, str(HERE / "ci-targets.py"), source], text=True
        ).splitlines()
        self.assertGreater(len(transported), 1)
        self.assertTrue(all(len(part.encode("utf-8")) <= ci.LIMIT for part in transported))
        reconstructed = subprocess.check_output(
            ["bash", "-c", 'printf "%s" "$*"', "check", *transported], text=True
        )
        self.assertEqual(reconstructed, source)


def recipe_lines(plan):
    """The plan's lines without make's "Nothing to be done" notes, which a parallel `make -n`
    prints for a goal or not depending on whether another goal's line started meanwhile."""
    return [line for line in plan.splitlines() if not NOTHING_TO_DO.match(line)]


NOTHING_TO_DO = re.compile(r"^g?make(\[\d+\])?: Nothing to be done for '[^']*'\.$")


class MakeScopeTests(unittest.TestCase):
    ROOT = "+Silmaril.Logic.ATP.LRAT.Examples"

    def check_plan(self, targets, *, fragment=None, jobs=2):
        files = [] if fragment is None else ["-f", "Makefile", "-f", "-"]
        return subprocess.check_output(
            ["make", "-n", "--no-print-directory", *files,
             f"SHELL={HERE / 'check-build-targets.sh'}", "LAKE=:", "PYTHON=:",
             f"CHECK_TARGETS={targets}", f"CHECK_JOBS={jobs}", "CHECK_BUILD_TARGETS=", "check"],
            cwd=HERE.parent, input=fragment, text=True,
        )

    def test_ordinary_check_builds_build_only_root(self):
        plan = self.check_plan(self.ROOT)
        self.assertIn(f"set -- {self.ROOT} $targets;", plan)
        self.assertIn(': build --wfail "$@"', plan)

    def test_one_strict_build_before_any_group(self):
        module = "+tests.cerberus.CjsonArrayItemMachine"
        date = "+Silmaril.Formats.DatetimeInterop.Thms"
        roots = [self.ROOT, module, date]
        companions = ["ci_cjson_array_item_machine", "+Silmaril.Formats.Cbor.Temporal.Thms",
                      "+Silmaril.Formats.DateInterop.Thms", date, "+Silmaril.Formats.ISO8601.Date.Defs"]
        for handoff in ("", ci.PROVE_CHECK_MAKEFILE):
            result = subprocess.run(
                ["make", "--no-print-directory", "-f", "Makefile", "-f", "-", "check",
                 "CHECK_JOBS=8", "LAKE=false", "LAKE_CACHE_RECORD=",
                 "CHECK_BUILD_TARGETS=", "CHECK_TARGETS=" + " ".join(roots)],
                cwd=HERE.parent, input=handoff, capture_output=True, text=True,
            )
            self.assertNotEqual(result.returncode, 0)
            expected = companions if handoff else roots + companions
            self.assertEqual(result.stdout.split(), ["false", "build", "--wfail", *expected])

    def test_cerberus_runtime_selection_and_failure(self):
        # Import edits put the affected consumers in scope, in Lake's order.
        scope = ("+Silmaril.Cerberus.Core.Thms +tests.cerberus.ShiftRuntime "
                 "+tests.cerberus.NullPointerEquality +tests.cerberus.ShiftRuntime")
        for fragment in (None, ci.PROVE_CHECK_MAKEFILE):
            plan = self.check_plan(scope, fragment=fragment)
            self.assertIn("lean -DwarningAsError=true --run", plan)
            self.assertEqual(re.findall(r"tests/cerberus/(\w+)\.lean", plan),
                             ["NullPointerEquality", "ShiftRuntime"])
            self.assertNotIn("ci_cjson_", plan)
        # A successful build is insufficient. A failing runtime must fail Make.
        result = subprocess.run(
            ["make", "check-runtime-cerberus", f"CHECK_TARGETS={scope}", "LAKE=false"],
            cwd=HERE.parent, capture_output=True, text=True,
        )
        self.assertIn("--run", result.stdout)
        self.assertNotEqual(result.returncode, 0)

    def test_cerberus_modules_cover_the_library_recipe_once(self):
        def runtime(targets):
            return subprocess.check_output(
                ["make", "-n", "check-runtime-cerberus", f"CHECK_TARGETS={targets}"],
                cwd=HERE.parent, text=True,
            )
        modules = (HERE.parent / "tests" / "cerberus").glob("*.lean")
        scope = " ".join(f"+tests.cerberus.{p.stem}" for p in modules)
        full = runtime("CerberusTests")
        self.assertEqual(runtime(scope), full)
        self.assertEqual(runtime(f"CerberusTests {scope}"), full)
        self.assertEqual(runtime("+tests.cerberus.BmcAsserted"), runtime(""))

    def test_cerberus_native_consumer_and_companions_run_once(self):
        module, exe = "+tests.cerberus.CjsonArrayItemMachine", "ci_cjson_array_item_machine"
        for scope in (module, exe, f"{module} {exe}"):
            plan = self.check_plan(scope, fragment=ci.PROVE_CHECK_MAKEFILE)
            self.assertEqual(re.findall(r"\.lake/build/bin/(ci_cjson_\w+)", plan), [exe])
            self.assertEqual(f"set -- {exe} $targets;" in plan, scope == module)
            self.assertEqual(plan.count("check_cjson_array_item_native.py"), 1)
            self.assertEqual(plan.count("check_cjson_array_item_inputs.py"), 1)
            self.assertNotIn("tests/cerberus/", plan)

    def test_cerberus_oracle_replays_selected_executable(self):
        exe = "ci_cerberus_parameter_call"
        plan = self.check_plan(f"{exe} {exe}", fragment=ci.PROVE_CHECK_MAKEFILE)
        self.assertEqual(re.findall(r"\.lake/build/bin/(ci_cerberus_\w+)", plan), [exe])
        self.assertIn("oracle/call-id/core.sexp.gz", plan)
        # The genuine oracle retains the complete replay. Build only missing siblings.
        siblings = subprocess.check_output(
            ["make", "-s", "check-prebuild", "LAKE=echo", "CHECK_JOBS=4",
             f"CHECK_TARGETS=ci_cerberus_genuine_oracle {exe}"], cwd=HERE.parent, text=True,
        )
        self.assertIn("build --wfail ci_cerberus_elaboration_oracle ci_cerberus_integer_cast", siblings)
        self.assertNotIn(exe, siblings)
        standalone = subprocess.check_output(
            ["make", "-n", "cerberus-oracle", "CHECK_TARGETS="], cwd=HERE.parent, text=True,
        )
        replays = re.findall(r"\.lake/build/bin/ci_cerberus_\w+", standalone)
        self.assertEqual(len(set(replays)), 4)
        genuine = self.check_plan(f"ci_cerberus_genuine_oracle {exe}")
        self.assertEqual(re.findall(r"\.lake/build/bin/ci_cerberus_\w+", genuine), replays)

    def test_full_prove_schedule_preserves_recipes_and_strict_prebuild(self):
        full = subprocess.check_output(["make", "-s", "scope"], cwd=HERE.parent, text=True).strip()

        def schedule(jobs):
            plan = self.check_plan(full, jobs=jobs, fragment=ci.PROVE_CHECK_MAKEFILE)
            groups, recipes = plan.split(f"make -j{jobs} CHECK_GROUP_BUILD=: ", 1)[1].split("\n", 1)
            prebuild = subprocess.check_output(
                ["make", "-s", "check-prebuild", "LAKE=echo", f"CHECK_JOBS={jobs}",
                 f"CHECK_TARGETS={full}"], cwd=HERE.parent, text=True,
            )
            return groups.split(), recipe_lines(recipes), prebuild

        narrow, expected, targets = schedule(4)
        wide, actual, built = schedule(8)
        self.assertGreater(len(wide), len(narrow))
        self.assertCountEqual(actual, expected)
        self.assertIn("build --wfail", targets)
        self.assertEqual(built, targets)

    def test_verified_handoff_shares_the_check_recipe(self):
        ordinary = self.check_plan(self.ROOT)
        hosted = self.check_plan(self.ROOT, fragment=ci.PROVE_CHECK_MAKEFILE)
        expected = ordinary.replace(f"set -- {self.ROOT} $targets;", "set -- $targets;")
        self.assertCountEqual(recipe_lines(hosted), recipe_lines(expected))

    def test_empty_scope_runs_source_checks_without_building(self):
        plan = self.check_plan("")
        self.assertIn("scripts/check-layout.sh", plan)
        self.assertIn('set -- $targets; if [ "$#" -gt 0 ]; then', plan)
        with self.assertRaisesRegex(ValueError, "source-only make check"):
            ci.run_prove_checks([], 2)

    def test_explorer_scope_keeps_source_unit_and_evidence_checks(self):
        plan = self.check_plan("cexplorer-export", fragment=ci.PROVE_CHECK_MAKEFILE, jobs=4)
        for script in ["scripts/check-layout.sh", "tools/compiler-explorer/check.sh",
                       "tools/compiler-explorer/tests/test_cexplorer.py",
                       "tools/compiler-explorer/tests/view.test.mjs"]:
            self.assertIn(script, plan)

    def test_explorer_consumers_match_the_strict_evidence_build(self):
        # Exercise both entry points, stopping at the strict build before any probes run.
        with tempfile.TemporaryDirectory() as tmp:
            lake = Path(tmp) / "lake"
            lake.write_text('#!/bin/sh\necho "$@"\nexit 42\n')
            lake.chmod(0o755)

            def build_args(*args):
                result = subprocess.run(args, cwd=HERE.parent, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, env={**os.environ, "LAKE": str(lake)})
                self.assertEqual(result.returncode, 42, result.stdout)
                command = result.stdout.split()
                self.assertEqual(command[:2], ["build", "--wfail"])
                return command[2:]

            probe = build_args("tools/compiler-explorer/field-cast-runtime/check.sh")
            combined = build_args("tools/compiler-explorer/check.sh", tmp)
        self.assertCountEqual(probe, ["+Silmaril.Compiler.C.Sem.C2Activation.Defs",
                                      "+Silmaril.Project.CompilesTo.Probe.Defs",
                                      "+Silmaril.Cerberus.Core.Outcome.Defs"])
        roots = subprocess.check_output(
            ["make", "-s", "-f", "Makefile", "-f", "-", "roots"],
            cwd=HERE.parent, text=True, input="roots: ; @echo $(EXPLORER_EVIDENCE_ROOTS)\n",
        )
        self.assertEqual(combined[0], "cexplorer-export")
        self.assertCountEqual(combined[1:], [*roots.split(), *probe])

    def test_lake_module_plans_keep_explorer_and_pending_replays(self):
        evidence = "tools/compiler-explorer/check.sh"
        probe = "scripts/logic-graph/test-incremental.sh"
        hets = "+Silmaril.LogicGraph.Audit.Defs +Silmaril.LogicGraph.Catalogue.Defs +Silmaril.LogicGraph.Hets.Defs"
        for targets, explorer, pending in [
            ("+Silmaril.Project.Shapes.CompilesTo.Explorer.Thms +CompilesToExamples.Explorer.Rows", 1, 0),
            ("+CompilesToExamples.Explorer.Rows", 1, 0),
            ("+Silmaril.Compiler.Explorer.Text.Thms", 1, 0),
            ("+Silmaril.LogicGraph.Hets.Defs", 0, 1),
            (hets, 0, 1),
            (hets + " +CompilesToExamples.Explorer.C2C.Runs +CompilesToExamples.CompactLayout.Checks", 1, 1),
            ("+CompilesToExamples.CompactLayoutScalar.Checks +Silmaril.LogicGraph.Catalogue.Defs", 0, 0),
        ]:
            for jobs, fragment in [(2, None), (4, ci.PROVE_CHECK_MAKEFILE)]:
                with self.subTest(targets=targets, jobs=jobs):
                    plan = self.check_plan(targets, jobs=jobs, fragment=fragment)
                    self.assertEqual(plan.count(evidence), explorer)
                    self.assertEqual(plan.count("tools/compiler-explorer/tests/test_cexplorer.py"), 1)
                    self.assertEqual(plan.count("tools/compiler-explorer/tests/view.test.mjs"), 1)
                    self.assertEqual(plan.count(probe), pending)
                    if pending:
                        # The probe edits the checkout after all source and evidence readers finish.
                        self.assertIn(probe, recipe_lines(plan)[-1])

    def test_only_the_verified_proof_handoff_narrows_sources(self):
        scope = "+Silmaril.SSA.RVSDG.Theta.Thms"
        for jobs in (2, 3, 4):
            default = self.check_plan(scope, fragment=ci.PROVE_CHECK_MAKEFILE, jobs=jobs)
            proof = self.check_plan(scope, jobs=jobs,
                                    fragment=ci.PROVE_CHECK_MAKEFILE + ci.PROOF_SOURCE_MAKEFILE)
            for script in ("scripts/check-layout.sh", "tests/ssa/RVSDG.lean",
                           "+tests.ssa.RVSDGTheta"):
                self.assertIn(script, proof)
            for script in ("tests/acl2/check_dependencies.py", "scripts/check-wasm-sim.py",
                           "tools/compiler-explorer/tests/test_cexplorer.py",
                           "tools/corpus/check_sqlite_build_query_inputs.py",
                           "lps_probes.py", "examples/layout/gen-lean.sh"):
                self.assertIn(script, default)
                self.assertNotIn(script, proof)
        self.assertEqual(ci.check_command(ci.PROOF_SOURCE_MAKEFILE)
                         .replace(ci.PROOF_SOURCE_MAKEFILE, ""), ci.PROVE_CHECK_COMMAND)
        with patch.dict(os.environ, CHECK_SOURCE_SET="proof"):
            self.assertIn("lps_probes.py", self.check_plan(scope))

    def test_group_build_is_in_prebuild_and_direct_invocation(self):
        scope = "+Silmaril.SSA.RVSDG.Theta.Thms"
        fixture = "+tests.ssa.RVSDGTheta"
        group = "check-runtime-rvsdg"
        plan = self.check_plan(scope)
        self.assertIn(f": {fixture}", plan)
        self.assertNotIn("tests/ssa/RVSDGTheta.lean", plan)
        self.assertIn("tests/ssa/RVSDG.lean", plan)  # Runtime evaluation stays fresh.
        prebuild = subprocess.check_output(
            ["make", "--no-print-directory", "check-prebuild", "LAKE=echo", f"CHECK_TARGETS={scope}"],
            cwd=HERE.parent, text=True,
        )
        standalone = subprocess.check_output(
            ["make", "-n", group, f"CHECK_TARGETS={scope}"], cwd=HERE.parent, text=True,
        )
        self.assertIn(fixture, prebuild.split())
        self.assertIn(f"build --wfail {fixture}", standalone)

    def test_rvsdg_proof_roots_match_the_group_recipes(self):
        config = tomllib.loads((HERE.parent / "lakefile.toml").read_text())
        library, = (lib for lib in config["lean_lib"] if lib["name"] == "RVSDGProofTests")
        full = subprocess.check_output(["make", "-s", "scope"], cwd=HERE.parent, text=True)
        self.assertIn(library["name"], full.split())
        plan = self.check_plan("Silmaril")
        self.assertCountEqual(library["globs"], re.findall(r"\+(tests\.ssa\.RVSDG\w+)", plan))
        runtime = re.findall(r"tests/ssa/RVSDG\w*\.lean", plan)
        fixtures = (HERE.parent / "tests/ssa").glob("RVSDG*.lean")
        self.assertCountEqual(
            [path.stem for path in fixtures],
            [module.split(".")[-1] for module in library["globs"]] + [Path(p).stem for p in runtime],
        )
        for module in library["globs"]:
            path = module.replace(".", "/") + ".lean"
            self.assertNotIn(path, plan)
            self.assertNotRegex((HERE.parent / path).read_text(), r"#eval\b|\b(?:IO\.|include_str|include_bytes)")

    def test_graph_entry_proofs_use_the_strict_build(self):
        config = tomllib.loads((HERE.parent / "lakefile.toml").read_text())
        name = "WasmIndirectGraphEntryTests"
        library, = (lib for lib in config["lean_lib"] if lib["name"] == name)
        self.assertEqual(library["srcDir"], "tests/wasm/indirect-graph-entry")
        self.assertCountEqual(library["roots"], ["Regression", "Nested", "Loop", "LoopResume"])
        self.assertNotIn("globs", library)
        self.assertEqual(library["leanOptions"], {"autoImplicit": False, "warningAsError": True})
        full = subprocess.check_output(["make", "-s", "scope"], cwd=HERE.parent, text=True)
        self.assertIn(name, full.split())
        scope = "+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.Control.Thms"
        plan = self.check_plan(scope)
        self.assertIn(f": {name}", plan)
        self.assertNotIn(library["srcDir"], plan)
        flags = "-DautoImplicit=false -DwarningAsError=true"
        self.assertIn(f"env /bin/sh -ec 'lean {flags} tests/wasm/direct-call-sos/Regression.lean; "
                      f"lean {flags} tests/wasm/indirect-call-resolution/Regression.lean;'", plan)
        runtime = self.check_plan("+Silmaril.Wasm.Execution.Core.MemoryProfile.Thms wasm-opt")
        self.assertNotIn(name, runtime)
        self.assertIn("env lean -DwarningAsError=true --run tests/wasm/memory-profile/Regression.lean", runtime)
        self.assertIn("--report build/wasm-checks.json", runtime)

    def test_prebuilt_is_not_a_make_goal(self):
        result = subprocess.run(["make", "-n", "check-prebuilt"], cwd=HERE.parent,
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("No rule to make target 'check-prebuilt'", result.stderr)


if __name__ == "__main__":
    unittest.main()
