"""Exercise Life scope decisions against Git test merges and sparse checkouts."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


CLASSIFIER: Path = Path(__file__).with_name("standalone_exes.py").resolve()
PACKAGE: str = 'name = "silmaril"\n\n[[lean_lib]]\nname = "Silmaril"\n\n'
EXISTING_TOOL: str = '[[lean_exe]]\nname = "elf-pages"\nroot = "ElfPages"\nsrcDir = "tools/elf-pages"\n\n'
ADDED_TOOL: str = (
    '# Standalone explorer output.\n'
    '[[lean_exe]]\nname = "sqlelf-pages"\nroot = "SqlelfPages"\nsrcDir = "tools/sqlelf-pages"\n\n'
)
LAKEFILE_WITH_TOOL: str = PACKAGE + ADDED_TOOL + EXISTING_TOOL


class StandaloneExecutableScope(unittest.TestCase):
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

    def assert_scope(self, expected: int, base: str | None = None) -> None:
        result = subprocess.run(
            [sys.executable, "-I", str(CLASSIFIER), self.base if base is None else base],
            cwd=self.root, capture_output=True, text=True, check=False,
        )
        self.assertEqual(result.returncode, expected, result.stderr)

    def test_standalone_tool(self) -> None:
        self.merge_changes()
        self.assert_scope(0)

    def test_standalone_tool_with_makefile_edit(self) -> None:
        self.merge_changes(Makefile="# Add a recipe for the standalone tool\n")
        self.assert_scope(0)

    def test_changed_life_proof(self) -> None:
        self.merge_changes(**{"Silmaril/Proofs/Automata/CA/Life/Universality/Main.lean": "module\n"})
        self.assert_scope(1)

    def test_changed_lake_library_config(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_TOOL.replace('name = "Silmaril"', 'name = "Other"'))
        self.assert_scope(1)

    def test_changed_manifest(self) -> None:
        self.merge_changes(**{"lake-manifest.json": "{}\n"})
        self.assert_scope(1)

    def test_malformed_lakefile(self) -> None:
        self.merge_changes(lakefile=LAKEFILE_WITH_TOOL + 'broken = [\n')
        self.assert_scope(1)

    def test_base_must_match_merge_first_parent(self) -> None:
        self.merge_changes()
        for base in (self.stale_base, self.git("rev-parse", "HEAD^2"), "", "not-a-sha"):
            with self.subTest(base=base):
                self.assert_scope(1, base=base)


if __name__ == "__main__":
    unittest.main(verbosity=2)
