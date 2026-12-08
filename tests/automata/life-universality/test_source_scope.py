"""Exercise Life scope decisions against Git test merges and sparse checkouts."""

from contextlib import chdir
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys
import tempfile
import unittest


CLASSIFIER: Path = Path(__file__).with_name("source_scope.py").resolve()
SCOPE = run_path(str(CLASSIFIER))
TARGET: str = "+Silmaril.Automata.CA.Life.Universality.Thms"
COMPUTATION: str = "LeanTheory.Theory.Life.Computation"
PACKAGE: str = (
    'name = "silmaril"\n\n[[lean_lib]]\nname = "Silmaril"\n'
    'roots = ["Silmaril.Prelude"]\nglobs = ["Silmaril.Automata.CA.+"]\n\n'
)
EXISTING_TOOL: str = '[[lean_exe]]\nname = "elf-pages"\nroot = "ElfPages"\nsrcDir = "tools/elf-pages"\n\n'
ADDED_TOOL: str = (
    '# Standalone explorer output.\n'
    '[[lean_exe]]\nname = "sqlelf-pages"\nroot = "SqlelfPages"\nsrcDir = "tools/sqlelf-pages"\n\n'
)
LAKEFILE_WITH_TOOL: str = PACKAGE + ADDED_TOOL + EXISTING_TOOL
LAKEFILE_WITH_GLOBS: str = (PACKAGE + EXISTING_TOOL).replace(
    '"Silmaril.Automata.CA.+"',
    '"Silmaril.Automata.CA.+", "Silmaril.Markup.+", "Silmaril.Proofs.Markup.+"',
)


class LifeSourceScope(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root: Path = Path(directory.name)
        self.git("init", "--quiet", "--initial-branch=main")
        self.git("config", "user.name", "Life scope test")
        self.git("config", "user.email", "life-scope@example.invalid")
        self.write("lakefile.toml", PACKAGE + EXISTING_TOOL)
        self.write("Makefile", "# Repository checks\n")
        self.stale_base: str = self.commit("Initial package")
        self.write("README.md", "# Fixture\n")
        self.base: str = self.commit("Base at test merge")
        bin_directory = tempfile.TemporaryDirectory()
        self.addCleanup(bin_directory.cleanup)
        self.sysroot: Path = Path(bin_directory.name)
        self.bin_dir: Path = self.sysroot / "bin"
        self.bin_dir.mkdir()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def write(self, path: str, content: str) -> None:
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content, encoding="utf-8")

    def commit(self, message: str) -> str:
        self.git("add", "--all")
        self.git("commit", "--quiet", "--no-gpg-sign", "-m", message)
        return self.git("rev-parse", "HEAD")

    def merge_changes(self, lakefile: str = LAKEFILE_WITH_TOOL, **files: str) -> None:
        self.git("switch", "--quiet", "-c", "pull-request")
        self.write("lakefile.toml", lakefile)
        self.write("tools/sqlelf-pages/SqlelfPages.lean", "def main : IO Unit := pure ()\n")
        for path, content in files.items():
            self.write(path, content)
        self.commit("PR changes")
        self.git("switch", "--quiet", "main")
        self.git("merge", "--quiet", "--no-ff", "--no-gpg-sign", "-m", "Test merge", "pull-request")
        self.git(
            "sparse-checkout", "set", "Silmaril/Automata/CA", "Silmaril/Proofs/Automata/CA",
            "tests/automata/life-universality",
        )

    def lean_output(self, output: str, status: int = 0, known_toolchain: bool = True) -> None:
        lean = self.bin_dir / "lean"
        plugin = self.sysroot / "lib/lean/libLake_shared.so"
        args = [
            f"--plugin={plugin}=initialize_Lake_Load_Workspace", "-DwarningAsError=true",
            "--run", str(CLASSIFIER.with_name("ScopeImports.lean")), TARGET.removeprefix("+"),
        ]
        sha = SCOPE["REVIEWED_LEAN_SHA"] if known_toolchain else "unknown"
        lean.write_text(
            f"#!{sys.executable}\nimport sys\n"
            f"if sys.argv[1:] == ['--version']:\n    print('Lean (commit {sha}, Release)')\n    sys.exit(0)\n"
            f"if sys.argv[1:] == ['--print-prefix']:\n    print({str(self.sysroot)!r})\n    sys.exit(0)\n"
            f"assert sys.argv[1:] == {args!r}\n"
            f"print({output!r})\nsys.exit({status})\n",
            encoding="utf-8",
        )
        lean.chmod(0o755)

    def assert_scope(self, expected: str = "", base: str | None = None) -> None:
        result = subprocess.run(
            [sys.executable, "-I", str(CLASSIFIER), self.base if base is None else base, TARGET],
            cwd=self.root, capture_output=True, text=True, check=False,
            env={**os.environ, "PATH": f"{self.bin_dir}{os.pathsep}{os.environ['PATH']}"},
        )
        self.assertEqual(result.returncode, 0 if expected else 1, result.stderr)
        self.assertEqual(result.stdout.strip(), expected)

    def test_standalone_tool(self) -> None:
        self.merge_changes()
        self.assert_scope("standalone_exes")

    def test_standalone_tool_with_makefile_edit(self) -> None:
        self.merge_changes(Makefile="# Add a recipe for the standalone tool\n")
        self.assert_scope("standalone_exes")

    def test_changed_life_proof(self) -> None:
        self.merge_changes(**{"Silmaril/Proofs/Automata/CA/Life/Universality/Main.lean": "module\n"})
        self.assert_scope()

    def test_changed_lake_library_config(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_TOOL.replace('name = "Silmaril"', 'name = "Other"'))
        self.assert_scope()

    def test_changed_manifest(self) -> None:
        self.merge_changes(**{"lake-manifest.json": "{}\n"})
        self.assert_scope()

    def test_malformed_lakefile(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_TOOL + 'broken = [\n')
        self.assert_scope()

    def test_base_must_match_merge_first_parent(self) -> None:
        self.merge_changes()
        for base in (self.stale_base, self.git("rev-parse", "HEAD^2"), "", "not-a-sha"):
            with self.subTest(base=base):
                self.assert_scope(base=base)

    def test_globs_outside_life_imports(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS, **{"regions.toml": 'name = "Markup"\n'})
        self.lean_output('["LeanTheory.Theory.Life.Computation", "Silmaril.MarkupLike.Proof"]')
        self.assert_scope("library_globs")

    def test_glob_matches_life_target(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS.replace("Silmaril.Markup.+", "Silmaril.Automata.+"))
        self.lean_output('["LeanTheory.Theory.Life.Computation"]')
        self.assert_scope()

    def test_glob_matches_transitive_import(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS)
        self.lean_output('["LeanTheory.Theory.Life.Computation", "Silmaril.Proofs.Markup.Helper"]')
        self.assert_scope()

    def test_unknown_lake_imports(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS)
        for output, status in (("not JSON", 0), ("[]", 0), ('["LeanTheory.Theory.Life.Computation"]', 1)):
            with self.subTest(output=output, status=status):
                self.lean_output(output, status)
                self.assert_scope()

    def test_glob_removal(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS.replace('"Silmaril.Automata.CA.+", ', ""))
        self.lean_output('["LeanTheory.Theory.Life.Computation"]')
        self.assert_scope()

    def test_changed_toolchain_with_globs(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS, **{"lean-toolchain": "leanprover/lean4:nightly"})
        self.lean_output('["LeanTheory.Theory.Life.Computation"]')
        self.assert_scope()

    def test_unreviewed_toolchain_already_on_base(self) -> None:
        self.write("lean-toolchain", "leanprover/lean4:future\n")
        self.base = self.commit("Change toolchain on the base branch")
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS)
        self.lean_output('["LeanTheory.Theory.Life.Computation"]', known_toolchain=False)
        self.assert_scope()

    def test_changed_workflow_with_globs(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_GLOBS, **{".github/workflows/life-universality.yml": "jobs: {}\n"})
        self.lean_output('["LeanTheory.Theory.Life.Computation"]')
        self.assert_scope()

    def test_native_overlapping_providers(self) -> None:
        try:
            sysroot = SCOPE["reviewed_lean_sysroot"]()
        except (OSError, ValueError, subprocess.CalledProcessError):
            self.skipTest("native fixture requires the reviewed Lake toolchain")
        self.write("lean-toolchain", (CLASSIFIER.parents[3] / "lean-toolchain").read_text(encoding="utf-8"))
        requires = "".join(f'[[require]]\nname = "{name}"\npath = "{name}"\n\n' for name in ("first", "second"))
        self.write("lakefile.toml", PACKAGE + requires)
        self.write(TARGET.removeprefix("+").replace(".", "/") + ".lean", f"module\nimport {COMPUTATION}\n")
        for name, leaf in (("first", "FirstOnly"), ("second", "SecondOnly")):
            self.write(
                f"{name}/lakefile.toml",
                f'name = "{name}"\n\n[[lean_lib]]\nname = "LeanTheory"\n'
                f'globs = ["{COMPUTATION}", "LeanTheory.{leaf}"]\n',
            )
            self.write(f"{name}/LeanTheory/Theory/Life/Computation.lean", f"module\nimport LeanTheory.{leaf}\n")
            self.write(f"{name}/LeanTheory/{leaf}.lean", "module\n")
        subprocess.run([sysroot / "bin/lake", "update"], cwd=self.root, capture_output=True, check=True)
        graph = subprocess.check_output(
            [sysroot / "bin/lake", "query", "--no-build", "--no-cache", "--wfail", "--json", f"{TARGET}:transImports"],
            cwd=self.root, text=True,
        )
        self.assertIn(COMPUTATION, graph)
        self.assertNotEqual("LeanTheory.FirstOnly" in graph, "LeanTheory.SecondOnly" in graph)
        with chdir(self.root), self.assertRaises(subprocess.CalledProcessError) as failed:
            SCOPE["life_imports"](TARGET.removeprefix("+"))
        self.assertIn(f"{COMPUTATION} has 2 workspace providers", failed.exception.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
