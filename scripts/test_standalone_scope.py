"""Exercise the real scope binary and Make plans without building any targets."""

import os
import runpy
import shutil
import subprocess
import tempfile
import unittest
from contextlib import chdir
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
WASM = "tests/wasm/global-profile/Regression.lean"
SQLAR = "tests/formats/sqlar/Catalog.lean"
WRITER = "tests/formats/sqlite-shell/SqliteWriteProfile.lean"
REPLAY = "tools/compiler-explorer/Replay.lean"
LOOP = "tests/semantics/tla-quint/CallSpec.lean"
SCRIPT = "scripts/check-sqlite-translation-record.py"
PREDICATES = "tests/semantics/tla-named-functions/CachePredicates.lean"
KEY = "Silmaril/Logic/ACL2/X86Run/Status/TlbKey/Tests.lean"
UNUSED = "tests/acl2/BookSource.lean"
ASSET_PROBE = ('probe:;@affected=fixture; targets=partial; lake_scope() { echo original; }; '
               '$(preserve_asset_scope); echo "$$targets"')


class StandaloneScope(unittest.TestCase):
    def command(self, *args):
        return subprocess.check_output(args, cwd=self.root, text=True).strip()

    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        for name in ("Makefile", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "scripts/check-scope-exclusions.py", "scripts/check-build-targets.sh",
                     "examples/wasm-components/README.md",
                     WASM, WRITER, REPLAY, SQLAR, LOOP, SCRIPT, UNUSED, PREDICATES, KEY):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, dest)
        self.command("git", "init", "-q")
        self.command("git", "add", ".")
        self.base = self.command("git", "write-tree")

    def select(self, *paths):
        if not shutil.which("cov-lake-cache"):
            self.skipTest("Lake scope tool not installed")
        for name in paths:
            with (self.root / name).open("a") as stream:
                stream.write("\n")
        return self.command("make", "-s", "scope", "BASE=" + self.base)

    def plan(self, targets, *groups):
        return self.command("make", "-ns", "LAKE=:", "PYTHON=:",
                            f"SHELL={self.root}/scripts/check-build-targets.sh",
                            "CHECK_JOBS=4", "CHECK_TARGETS=" + targets, *groups)

    def test_mixed_inputs_keep_the_lake_target_and_standalone_runs(self):
        targets = self.select(WRITER, WASM, LOOP, SCRIPT)
        self.assertNotIn("Silmaril", targets.split())
        self.assertIn("sqlite_write_profile_tests", targets.split())
        plan = self.plan(targets, "check-runtime-core", "check-runtime-tla",
                         "check-integrations-tools", "check-integrations-lemon-wasm")
        for expected in (WASM, 'CallSpec ', 'tests/semantics/tla-quint/$suite.lean', SCRIPT, "sqlite_image_lean",
                         "tests/formats/sqlite-shell/check.py --writer"):
            self.assertIn(expected, plan)

    def test_fork_environment_and_prove_arguments_reach_the_consumers(self):
        # The helpers runner has no cov-lake-cache. Exercise the added recipe
        # directly with the writer root supplied by Lake in the mixed test.
        with (self.root / SQLAR).open("a") as fixture:
            fixture.write("\n")
        probe = ('probe:;@targets=sqlite_write_profile_tests; '
                 '$(scope_fixtures); echo "$$targets"')
        targets = self.command("make", "-s", "probe", "BASE=" + self.base, "--eval=" + probe)
        self.assertIn("sqlar-lean", targets.split())
        self.assertNotIn("Silmaril", targets.split())
        fork = self.command("env", "CHECK_TARGETS=" + targets, "make", "-ns", "check",
                            "LAKE=:", "PYTHON=:", f"SHELL={self.root}/scripts/check-build-targets.sh")
        for plan in (fork, self.plan(targets, "check")):
            self.assertIn("tests/formats/sqlar/reference.sh", plan)
            self.assertIn("tests/formats/sqlite-shell/check.py --writer", plan)

    def test_shared_indirect_input_keeps_both_drivers(self):
        targets = self.select(PREDICATES)
        self.assertNotIn("Silmaril", targets.split())
        plan = self.plan(targets, "check-runtime-tla")
        for suite in ("tla-named-functions", "tla-temporal-source"):
            self.assertIn(f"tests/semantics/{suite}/check.py", plan)

    def test_no_consumer_does_not_widen_scope(self):
        self.assertEqual(self.select(UNUSED), "")

    def test_removed_or_changed_imports_keep_the_check_and_other_lake_targets(self):
        first = self.select(WASM, KEY)
        self.assertIn("+Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests", first.split())
        self.assertNotIn("Silmaril", first.split())
        self.assertIn(WASM, self.plan(first, "check"))
        (self.root / WASM).write_text("import Lean\n")
        self.assertEqual(self.select(), first)
        (self.root / WASM).unlink()
        self.assertEqual(self.select(), first)
        (self.root / WRITER).unlink()
        self.assertIn("sqlite_write_profile_tests", self.select().split())

    def test_transitive_import_survives_pruning_once_in_both_modes(self):
        leaf = "Silmaril/SSA/Leaf.lean"
        middle = "Silmaril/SSA/Middle.lean"
        outer = "Silmaril/SSA/Outer.lean"
        for name, header in ((leaf, ""), (middle, "public import Silmaril.SSA.Leaf"),
                             (outer, "import Silmaril.SSA.Middle"),
                             (WASM, "public meta import Silmaril.SSA.Middle"),
                             (SQLAR, "import all Silmaril.SSA.Middle")):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("module\n" + header + "\n")
        self.command("git", "add", ".")
        self.base = self.command("git", "write-tree")
        self.assertEqual(self.select(), "")
        targets = self.select(leaf)
        self.assertEqual(targets.split(), ["+Silmaril.SSA.Outer", "sqlar-lean",
                                           "+Silmaril.Wasm.Execution.Core.GlobalProfile.Thms"])
        for jobs in (2, 4):
            plan = self.plan(targets, "CHECK_JOBS=" + str(jobs), "check")
            for fixture in (WASM, "tests/formats/sqlar/reference.sh"):
                self.assertEqual(plan.count(fixture), 1)
        self.assertCountEqual(self.select(WASM).split(), targets.split())
        (self.root / leaf).unlink()
        self.assertCountEqual(self.select().split(), targets.split())

    def test_probe_include_cannot_hide_full_fallback(self):
        full = self.command("make", "-s", "scope")
        for fixture, asset in ((LOOP, "tests/semantics/tla-quint/CallSpec.tla"),
                               ("tests/acl2/CheckPackageRecursion.lean",
                                "tests/acl2/package-recursive/setup.lsp"),
                               ("tests/numeric/daylight-saving/Regression.lean",
                                "tests/numeric/daylight-saving/Dublin-2025.tzif")):
            with self.subTest(asset=asset):
                for path in (fixture, asset):
                    (self.root / path).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(ROOT / path, self.root / path)
                self.command("git", "add", ".")
                self.base = self.command("git", "write-tree")
                self.assertEqual(self.select(asset), full)
                self.assertEqual(self.select(KEY), full)
                (self.root / asset).unlink()
                self.assertEqual(self.select(), full)

    def test_asset_guard_needs_only_parent_tree_entries(self):
        asset = self.root / "tests/semantics/tla-quint/CallSpec.tla"
        for value in ("old", "new"):
            asset.write_text(value)
            self.command("git", "add", ".")
            self.command("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                         "commit", "-qm", value)
        self.command("git", "config", "uploadpack.allowFilter", "true")
        self.command("git", "clone", "-q", "--depth=2", "--filter=blob:none",
                     self.root.as_uri(), "checkout")
        self.root /= "checkout"
        missing = "?" + self.command("git", "rev-parse", "HEAD^1:tests/semantics/tla-quint/CallSpec.tla")
        self.assertEqual(self.command("make", "-s", "probe", "BASE=HEAD^1", "--eval=" + ASSET_PROBE),
                         "original")
        self.assertIn(missing, self.command("git", "rev-list", "--objects", "--missing=print", "HEAD"))

    def test_asset_guard_accepts_missing_blobs_but_rejects_a_missing_tree(self):
        asset = "tests/semantics/tla-quint/CallSpec.tla"
        (self.root / asset).write_text("old asset\n")
        self.command("git", "update-index", "--add", "--info-only", asset)
        self.base = self.command("git", "write-tree", "--missing-ok")
        (self.root / asset).write_text("new asset\n")
        self.command("git", "add", asset)
        probe = ["make", "-s", "probe", "--eval=" + ASSET_PROBE]
        result = subprocess.run([*probe, "BASE=" + self.base], cwd=self.root,
                                text=True, capture_output=True, check=True)
        self.assertEqual(result.stdout.strip(), "original")
        self.assertNotIn("fatal:", result.stderr)
        if shutil.which("cov-lake-cache"):
            full = self.command("make", "-s", "scope")
            self.assertEqual(self.select(), full)
            self.assertEqual(self.select(KEY), full)

        # An untracked input must not hide an error reading the tracked diff.
        (self.root / "extra.txt").touch()
        result = subprocess.run([*probe, "BASE=missing-tree"],
                                cwd=self.root, text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")

    def test_newly_reachable_import_keeps_owner_and_asset_fallback(self):
        (self.root / WASM).write_text("module\nimport Side\n")
        (self.root / "Side.lean").write_text('module\ndef value := include_str "side.txt"\n')
        self.command("git", "add", ".")
        self.base = self.command("git", "write-tree")
        # No ordinary Lake target imports Side. A pure edit must still
        # select the fixture. Its untracked data is unknown to that graph.
        self.assertEqual(self.select("Side.lean"), "+Silmaril.Wasm.Execution.Core.GlobalProfile.Thms")
        self.assertEqual(self.select("side.txt"), self.command("make", "-s", "scope"))

    def test_data_only_and_mixed_import_keep_library_and_fixture(self):
        records = "silmaril/logic-graph/hets.toml"
        loader = "Silmaril/LogicGraph/Hets/Defs.lean"
        for name in (records, loader):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("")
        (self.root / WASM).write_text("module\nimport Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests\n")
        (self.root / SQLAR).write_text("module\nimport Silmaril.LogicGraph.Hets.Defs\n")
        self.command("git", "add", ".")
        self.base = self.command("git", "write-tree")
        data = self.select(records).split()
        self.assertEqual(data, ["+Silmaril.LogicGraph.Hets.Defs", "sqlar-lean"])
        mixed = self.select(KEY).split()
        self.assertCountEqual(mixed, data + ["+Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests",
                                              "+Silmaril.Wasm.Execution.Core.GlobalProfile.Thms"])

    def test_shared_scratch_fixture_reaches_both_checks(self):
        path = self.root / "examples/sqlite-source-spec/SqliteSourceSpec/Checks.lean"
        path.parent.mkdir(parents=True)
        path.write_text("module\nimport Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests\n")
        self.command("git", "add", ".")
        self.base = self.command("git", "write-tree")
        plan = self.plan(self.select(KEY), "check-integrations-tools")
        self.assertIn("examples/sqlite-source-spec/check.sh", plan)
        self.assertIn("examples/sqlite-named-bag/check.sh", plan)

    def test_full_fallback_has_no_scope_probes(self):
        full = self.command("make", "-s", "scope")
        self.assertEqual(self.select("lakefile.toml"), full)

    def test_unknown_and_misordered_paths_are_not_build_targets(self):
        tool = self.root / "cov-lake-cache"
        for answer in ("+tests/Unknown", "+Silmaril.Foo +" + WASM[:-5]):
            tool.write_text('#!/bin/sh\necho "' + answer + '"\n')
            tool.chmod(0o755)
            result = subprocess.run(["make", "-s", "scope", "BASE=" + self.base],
                                    cwd=self.root, env=dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}"),
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unexpected path in scope", result.stderr)

    def test_replay_driver_adds_evidence_without_replacing_lake_targets(self):
        def scope(targets=""):
            probe = f'probe:;@targets="{targets}"; $(scope_fixtures); echo "$$targets"'
            return self.command("make", "-s", "probe", "BASE=" + self.base, "--eval=" + probe)

        with (self.root / REPLAY).open("a") as driver:
            driver.write("\n")
        self.assertEqual(scope(), "cexplorer-export")
        mixed = scope("sqlite_write_profile_tests")
        self.assertEqual(mixed, "sqlite_write_profile_tests cexplorer-export")
        self.assertEqual(scope(mixed), mixed)
        self.assertEqual(self.plan(mixed, "check").count("tools/compiler-explorer/check.sh"), 1)
        self.command("git", "mv", REPLAY, "moved.lean")
        self.assertEqual(scope(), "cexplorer-export")
        self.command("git", "rm", "-f", "moved.lean")
        self.assertEqual(scope(), "cexplorer-export")

    def test_cast_only_and_full_explorer_each_run_the_probe_once(self):
        activation = "+Silmaril.Compiler.C.Sem.C2Activation.Defs"
        for jobs in (2, 4):
            for other in ("", " +CompilesToExamples.Explorer.Rows"):
                plan = self.plan(activation + other, "CHECK_JOBS=" + str(jobs), "check")
                self.assertEqual(plan.count("tools/compiler-explorer/check.sh"), bool(other))
                self.assertEqual(plan.count("tools/compiler-explorer/field-cast-runtime/check.sh"),
                                 not other)

    def test_prebuilt_series_shares_setup_but_stops_at_first_failing_lean(self):
        for name, body in {
            "lake": 'echo "$1"; test "$1" = env; shift; exec "$@"',
            "lean": 'echo "$*"; case "$*" in *Car.lean) exit 17;; esac',
        }.items():
            tool = self.root / name
            tool.write_text("#!/bin/sh -e\n" + body + "\n")
            tool.chmod(0o755)
        targets = ("+Silmaril.Formats.Cbor.Drisl.Debug.Text.Thms "
                   "+Silmaril.Formats.Dasl.Car.Thms +Silmaril.Containers.Adapter.Examples.Thms")
        args = ["make", "-s", "LAKE=lake", "CHECK_JOBS=8", "CHECK_TARGETS=" + targets, "check-runtime-formats"]
        direct = self.command(*args, "-n")
        self.assertIn("build --wfail +Silmaril.Formats.Cbor.Drisl.Model.Thms", direct)
        self.assertEqual(direct.count("env lean"), 3)
        result = subprocess.run([*args, "CHECK_GROUP_BUILD=:"], cwd=self.root, text=True,
                                env={**os.environ, "PATH": f"{self.root}:{os.environ['PATH']}"},
                                capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout.splitlines(), [
            "env",
            "-DwarningAsError=true --run tests/formats/DrislDebug.lean",
            "-DautoImplicit=false -DwarningAsError=true tests/formats/Car.lean",
        ])

    def test_follow_up_stays_outside_the_lake_environment(self):
        targets = "+Silmaril.Languages.Python.Core.Thms +Silmaril.Languages.Python.Compile.Locals.Thms"
        plan = self.command("make", "-ns", "LAKE=lake", "PYTHON=python3", "CHECK_GROUP_BUILD=:",
                            "CHECK_TARGETS=" + targets,
                            "check-integrations-operational")
        self.assertEqual(plan.count("env lean"), 2)
        self.assertIn('Regression.lean && LAKE="lake" python3 -I '
                      'tests/languages/python/integer-local-compiler/check_branches.py', plan)

    def test_groups_are_in_the_scope_table(self):
        groups = self.command("make", "-s", "groups", "--eval=groups:;@echo "
                              "$(sort $(filter %-fixtures,$(.VARIABLES))) && "
                              "echo $(sort $(addsuffix -fixtures,$(FIXTURE_GROUPS)))")
        declared, registered = groups.splitlines()
        self.assertEqual(declared, registered)

    def test_every_declared_fixture_has_a_concrete_owner_and_runs_for_it(self):
        # Read the declarations through Make, including new groups and fixtures.
        query = ("pair = $(1):$(firstword $(2))\n"
                 "pairs:;@echo $(strip $(foreach g,$(FIXTURE_GROUPS),$(call $(g)-fixtures,pair)))")
        rows = self.command("make", "-s", "--eval=" + query, "pairs").split()
        self.assertTrue(rows)
        entries = dict(row.split(":") for row in rows)
        self.assertEqual(len(entries), len(rows), "duplicate standalone input")
        # The sparse helpers job has no Makefile. Its companion allowlist
        # must remain disjoint from the real fixtures registered here.
        helpers = runpy.run_path(str(ROOT / "scripts/ci-proof-only.py"))
        self.assertFalse([p for p in entries if helpers["COMPANION"].fullmatch(p.encode())])
        full = self.command("make", "-s", "scope").split()
        groups = self.command("make", "-s", "CHECK_JOBS=4", "groups",
                              "--eval=groups:;@echo $(CHECK_RUNTIME_GROUPS) $(CHECK_INTEGRATION_GROUPS)").split()
        for path, owner in entries.items():
            self.assertTrue((ROOT / path).is_file(), path)
            if owner.startswith("+"):
                module = ROOT / (owner[1:].replace(".", "/") + ".lean")
                self.assertTrue(module.is_file(), (path, owner))
            else:
                self.assertIn(owner, full, path)
                self.assertNotEqual(owner, "Silmaril", path)
            self.assertIn(path, self.plan(owner, *groups), owner)
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text("import Lean\n")
        self.command("git", "add", ".")
        probe = 'probe:;@targets=; $(scope_fixtures); echo "$$targets"'
        selected = self.command("make", "-s", "probe", "BASE=" + self.base, "--eval=" + probe)
        self.assertEqual(set(selected.split()), set(entries.values()))

    def test_bare_rvsdg_owner_prebuilds_nested_theta_check(self):
        owner = "+Silmaril.SSA.RVSDG.Thms"
        nested = "+Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Check.Defs"
        for jobs in (2, 4):
            built = self.command("scripts/check-build-targets.sh", f"CHECK_JOBS={jobs}",
                                 "CHECK_TARGETS=" + owner, "check-runtime-core").split()
            self.assertIn(owner, built)
            self.assertIn(nested, built)
        self.assertNotIn(nested, self.plan("+Silmaril.SSA.LazyTarget.Thms", "check-runtime-core"))

    def test_parent_selects_both_intrinsic_checks_with_strict_prerequisites(self):
        parent = "+Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms"
        plan = self.plan(parent, "check")
        for name in ("OpSem", "Call"):
            self.assertIn("tests/wasm/intrinsic-machine/" + name + ".lean", plan)
        built = self.command("scripts/check-build-targets.sh", "CHECK_JOBS=4",
                             "CHECK_TARGETS=" + parent, "check-integrations-lemon-wasm").split()
        self.assertIn("+Silmaril.Wasm.Execution.Core.Intrinsic.Call.Thms", built)

    def test_proof_with_required_ssa_fixture_keeps_gates_on_both_runners(self):
        ci = runpy.run_path(str(ROOT / "scripts/ci-targets.py"))
        helpers = runpy.run_path(str(ROOT / "scripts/ci-proof-only.py"))
        witness = "+Silmaril.SSA.Example.Thms"
        fixture = "tests/ssa/BrookesLetParIterPureStructuralLaws.lean"
        proof = self.root / "Silmaril/SSA/Example/Thms.lean"
        self.command("git", "config", "user.email", "test@example.invalid")
        self.command("git", "config", "user.name", "Test")
        base = self.command("git", "commit-tree", self.base, "-m", "base")
        proof.parent.mkdir(parents=True)
        proof.write_text("module\n")
        for path, required in (("tests/ssa/example/Client.lean", False), (fixture, True)):
            with self.subTest(path=path):
                companion = self.root / path
                companion.parent.mkdir(parents=True, exist_ok=True)
                companion.write_text("import Lean\n")
                self.command("git", "add", "-A")
                tree = self.command("git", "write-tree")
                topic = self.command("git", "commit-tree", tree, "-p", base, "-m", "topic")
                merge = self.command("git", "commit-tree", tree, "-p", base, "-p", topic, "-m", "merge")
                self.command("git", "update-ref", "HEAD", merge)
                diff = self.command("git", "diff", "--raw", "-z", "--no-renames", base, merge)
                self.assertEqual(helpers["proof_only"](diff.encode()), not required)
                probe = 'probe:;@targets=' + witness + '; $(scope_fixtures); echo "$$targets"'
                selected = self.command("make", "-s", "probe", "BASE=" + self.base, "--eval=" + probe)
                self.assertEqual(len(selected.split()), 2 if required else 1)
                if shutil.which("cov-lake-cache"):
                    self.assertEqual(set(self.select().split()), set(selected.split()))
                with chdir(self.root), patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request",
                                                  GITHUB_BASE_REF="main", GITHUB_REF="refs/pull/1/merge",
                                                  GITHUB_SHA=merge):
                    cmd, build = ci["prove_plan"](selected.split())
                self.assertEqual(ci["PROOF_SOURCE_MAKEFILE"] in cmd, not required)
                if required:
                    self.assertIn(ci["HDD_KERNEL_CHECK"], cmd)
                    self.assertTrue(any(t.endswith(".StructuralLaws.Pure.Axioms") for t in build))
                    fork = self.command("env", "CHECK_TARGETS=" + selected, "make", "-ns", "check",
                                        "LAKE=:", "PYTHON=:", f"SHELL={self.root}/scripts/check-build-targets.sh")
                    for plan in (self.plan(selected, "check"), fork):
                        for action in (fixture, "tests/acl2/check_tlb.py", "tools/process-release/facts.py"):
                            self.assertIn(action, plan)
                companion.unlink()

    def test_editing_a_driver_or_helper_selects_only_its_consumers(self):
        cases = {
            "scripts/logic-graph/test-incremental.sh": {"+Silmaril.LogicGraph.Hets.Defs"},
            **{f"tests/formats/sqlite-shell/check_{name}.py": {"sqlite_lean"}
               for name in ("file", "matrix", "rowid", "transactions")},
            "tests/formats/sqlite-shell/check_memory.py": {"sqlite_lean", "sqlite_write_profile_tests"},
        }
        for path, expected in cases.items():
            with self.subTest(path=path):
                dest = self.root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / path, dest)
                self.command("git", "add", path)
                if shutil.which("cov-lake-cache"):
                    selected = self.select()
                else:
                    probe = 'probe:;@targets=; $(scope_fixtures); echo "$$targets"'
                    selected = self.command("make", "-s", "probe", "BASE=" + self.base, "--eval=" + probe)
                self.assertEqual(set(selected.split()), expected)
                plan = self.plan(selected, "check")
                self.assertEqual("tests/formats/sqlite-shell/check.py --writer" in plan,
                                 "sqlite_write_profile_tests" in expected)
                if "sqlite_lean" in expected:
                    self.assertTrue(any(line.endswith("tests/formats/sqlite-shell/check.py")
                                        for line in plan.splitlines()))
                else:
                    self.assertIn(path, plan)
                self.command("git", "rm", "-f", path)

    def test_key_module_selects_its_own_validators(self):
        targets = self.select(KEY)
        self.assertIn("+Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests", targets.split())
        self.assertNotIn("tests/acl2/check_tlb_key.py", self.plan("", "check-source"))
        self.assertIn("tests/acl2/check_tlb_key.py", self.plan(targets, "check-source"))

    def test_full_suite_includes_conditional_tlb_key_validators(self):
        full = self.command("make", "-s", "scope")
        plan = self.plan(full, "check-source")
        for directory in ("tests/acl2", "tools/acl2-x86isa"):
            self.assertIn(directory + "/check_tlb_key.py", plan)


if __name__ == "__main__":
    unittest.main()
