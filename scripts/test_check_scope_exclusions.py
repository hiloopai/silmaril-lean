import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("check_scope_exclusions",
                                              HERE / "check-scope-exclusions.py")
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)

LAKEFILE = """
name = "probe"

[[lean_lib]]
name = "Probe"
globs = ["Probe.+"]

[[lean_lib]]
name = "LemTests"
globs = ["tests.lem.Kernel"]

[[lean_lib]]
name = "Named"
srcDir = "examples/named"
globs = ["Other.+"]

[[lean_lib]]
name = "Rooted"
srcDir = "examples/rooted"

[[lean_exe]]
name = "tool"
srcDir = "tools/tool"
root = "Tool"

[[input_file]]
name = "fixture"
path = "tests/fixtures/pinned.json"

[[input_dir]]
name = "wit"
path = "specs/wit"
filter = { extension = ["wit"] }

[[input_dir]]
name = "blobs"
path = "examples/blobs"
"""

FILES = {
    "lakefile.toml": LAKEFILE,
    "Probe.lean": "module\n",
    "Probe/Include.lean": 'def s := include_str "../tests/lem/fixture.lem"\n'
                          'def b := include_bytes "../tests/hol4/data.bin"\n',
    "tests/lem/Kernel.lean": "module\n",
    "tests/lem/Driver.lean": "-- run by hand with `lake env lean`\n",
    "tests/lem/fixture.lem": "val x : bool\n",
    "tests/lem/sugar.py": "print()\n",
    "tests/hol4/data.bin": "x",
    "tests/hol4/basic.sh": "true\n",
    "tests/fixtures/pinned.json": "{}\n",
    "examples/rooted/Rooted/Main.lean": "module\n",
    "tools/tool/Tool.lean": "module\n",
    "examples/named/Named/Part.lean": "module\n",
    "specs/wit/README.md": "notes\n",
    "specs/wit/io.wit": "package x;\n",
    "examples/blobs/README.md": "notes\n",
    "docs/guide.md": "notes\n",
}


class ScopeExclusionGuard(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for path, text in FILES.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text, encoding="utf-8")
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        subprocess.run(["git", "-C", str(self.root), "add", "-A"], check=True)

    def tearDown(self):
        self.tmp.cleanup()

    def found(self, *globs):
        return {(glob, path) for glob, path, _ in guard.violations(self.root, globs)}

    def test_files_lake_never_reads_pass(self):
        self.assertEqual(self.found("docs/**", "tests/lem/*.py", "tests/hol4/*.sh",
                                    "tests/lem/Driver.lean", "specs/wit/*.md"), set())

    def test_a_module_under_an_exclusion_fails(self):
        self.assertEqual(self.found("tests/lem/*.lean"),
                         {("tests/lem/*.lean", "tests/lem/Kernel.lean")})
        self.assertEqual(self.found("examples/rooted/**"),
                         {("examples/rooted/**", "examples/rooted/Rooted/Main.lean")})
        self.assertEqual(self.found("tools/**"), {("tools/**", "tools/tool/Tool.lean")})
        # A library with globs keeps its default root, its own name.
        self.assertEqual(self.found("examples/named/**"),
                         {("examples/named/**", "examples/named/Named/Part.lean")})

    def test_an_included_file_under_an_exclusion_fails(self):
        self.assertEqual(self.found("tests/lem/*.lem", "tests/hol4/**"),
                         {("tests/lem/*.lem", "tests/lem/fixture.lem"),
                          ("tests/hol4/**", "tests/hol4/data.bin")})

    def test_an_untracked_included_file_still_fails(self):
        (self.root / "Probe/Generated.lean").write_text(
            'def g := include_str "../tests/lem/generated.txt"\n', encoding="utf-8")
        subprocess.run(["git", "-C", str(self.root), "add", "Probe/Generated.lean"], check=True)
        self.assertIn(("tests/lem/**", "tests/lem/generated.txt"), self.found("tests/lem/**"))

    def test_needs_inputs_respect_extension_filters(self):
        self.assertEqual(self.found("tests/fixtures/**"),
                         {("tests/fixtures/**", "tests/fixtures/pinned.json")})
        self.assertEqual(self.found("**/*.md"), {("**/*.md", "examples/blobs/README.md")})
        self.assertEqual(self.found("specs/**"), {("specs/**", "specs/wit/io.wit")})

    def test_allow_accepts_one_covered_input_and_must_stay_needed(self):
        run = lambda *args: subprocess.run(
            ["python3", "-I", str(HERE / "check-scope-exclusions.py"), "--root", str(self.root),
             *args], capture_output=True, text=True)
        self.assertEqual(run("**/*.md").returncode, 1)
        self.assertEqual(run("--allow", "examples/blobs/README.md", "--", "**/*.md").returncode, 0)
        stale = run("--allow", "examples/blobs/README.md", "--", "docs/**")
        self.assertEqual(stale.returncode, 1)
        self.assertIn("drop the allowance", stale.stderr)

    def test_git_glob_semantics(self):
        self.assertTrue(guard.glob_match("**/*.md", "a.md"))
        self.assertTrue(guard.glob_match("**/*.md", "x/y/a.md"))
        self.assertTrue(guard.glob_match("tests/lem/**", "tests/lem/a/b.thy"))
        self.assertFalse(guard.glob_match("tests/lem/*", "tests/lem/a/b.thy"))
        self.assertFalse(guard.glob_match("*.md", "x/a.md"))
        self.assertFalse(guard.glob_match("tests/lem/**", "tests/lemma/a"))


class RepositoryExclusions(unittest.TestCase):
    """The Makefile's own exclusions pass the guard that `make scope` runs."""

    def test_makefile_exclusions_cover_no_lake_input(self):
        root = HERE.parent
        out = subprocess.run(
            ["make", "-s", "-C", str(root), "-f", "Makefile", "-f", "-", "scope-exclusions"],
            input="scope-exclusions:\n\t@printf '%s\\n' $(SCOPE_EXCLUDE) -- "
                  "$(SCOPE_EXCLUDE_ALLOW)\n",
            capture_output=True, text=True, check=True).stdout.split("\n--")
        globs, allow = out[0].split(), out[1].split()
        found = guard.violations(root, globs)
        self.assertEqual({path for _, path, _ in found}, set(allow))
        self.assertTrue({"tests/lem/**", "tests/hol4/**", "tests/isabelle/**"} <= set(globs))


if __name__ == "__main__":
    unittest.main()
