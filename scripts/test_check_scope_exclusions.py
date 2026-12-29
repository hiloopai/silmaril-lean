import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib
import unittest

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check-scope-exclusions.py"
spec = importlib.util.spec_from_file_location("check_scope_exclusions", SCRIPT)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)

LAKEFILE = """
name = "probe"

[[lean_lib]]
name = "Probe"
globs = ["Probe.+"]

[[lean_lib]]
name = "Wide"
roots = ["Wide.Prelude"]
globs = ["Wide.Top.*", "Wide.Sub.+"]

[[lean_lib]]
name = "LemTests"
globs = ["tests.lem.Kernel"]

[[lean_lib]]
name = "Rooted"
srcDir = "examples/rooted"

[[lean_lib]]
name = "Named"
srcDir = "examples/named"
globs = ["Other.+"]

[[lean_exe]]
name = "tool"
srcDir = "tools/tool"
root = "Tool"

[[input_file]]
name = "fixture"
path = "tests/fixtures/pinned.json"

[[input_file]]
name = "generated"
path = "./out/../gen/data.json"

[[input_dir]]
name = "wit"
path = "specs/wit"
filter = { extension = ["wit"] }

[[input_dir]]
name = "patterned"
path = "specs/patterned"
filter = { extension = { endsWith = "wit" } }

[[input_dir]]
name = "blobs"
path = "examples/blobs"

[[input_dir]]
name = "empty"
path = "examples/empty"
"""

FILES = {
    "lakefile.toml": LAKEFILE,
    "lean-toolchain": "leanprover/lean4:v4\n",
    "Probe/Include.lean": 'def s := include_str "../tests/lem/fixture.lem"\n'
                          'def b := include_bytes "../tests/hol4/data.bin"\n',
    "Probe/Commented.lean": '-- include_str "../tests/lem/only-a-comment.lem"\n'
                            '/- outer /- include_str "../tests/lem/nested.lem" -/ still -/\n'
                            '/-- see from_file "../tests/data/doc.bin" -/\n'
                            'def c := \'"\'\n',
    "Probe/Reader.lean": 'blake3_def p from_file "../tests/data/p0.bin"\n'
                         'def d := "tests/data/dir"\n',
    "Probe/Runtime.lean": 'def main : IO Unit := do discard <| IO.FS.readFile "policy.toml"\n',
    "Wide/Top.lean": "module\n",
    "Wide/Top/Child.lean": "module\n",
    "Wide/Sub.lean": "module\n",
    "Wide/Sub/Child.lean": "module\n",
    "tests/lem/Kernel.lean": "module\n",
    "tests/lem/Driver.lean": 'def x := include_str "driver-only.lem"\n',
    "tests/lem/driver-only.lem": "val x : bool\n",
    "tests/lem/fixture.lem": "val x : bool\n",
    "tests/lem/only-a-comment.lem": "val x : bool\n",
    "tests/lem/nested.lem": "val x : bool\n",
    "tests/lem/sugar.py": "print()\n",
    "tests/hol4/data.bin": "x",
    "tests/hol4/basic.sh": "true\n",
    "tests/data/p0.bin": "x",
    "tests/data/doc.bin": "x",
    "tests/data/dir/a.bin": "x",
    "tests/fixtures/pinned.json": "{}\n",
    "examples/rooted/Rooted/Main.lean": "module\n",
    "examples/named/Named/Part.lean": "module\n",
    "tools/tool/Tool.lean": "module\n",
    "specs/wit/README.md": "notes\n",
    "specs/wit/io.wit": "package x;\n",
    "specs/patterned/README.md": "notes\n",
    "examples/blobs/README.md": "notes\n",
    "docs/guide.md": "notes\n",
    "policy.toml": "standard = []\n",
}


def repository(files, root):
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text, encoding="utf-8")
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)


class Fixture(unittest.TestCase):
    files = FILES

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        repository(self.files, self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def found(self, *globs):
        return {(glob, path) for glob, path, _ in guard.violations(self.root, globs)}

    def paths(self, *globs):
        return {path for _, path in self.found(*globs)}

    def run_guard(self, *args):
        return subprocess.run(["python3", "-I", str(SCRIPT), "--root", str(self.root), *args],
                              capture_output=True, text=True)


class ScopeExclusionGuard(Fixture):
    def test_shared_scan_keeps_policies_independent_and_new_scans_see_edits(self):
        (self.root / "Probe/New.lean").write_text("module\n")
        first = ["Probe/**", "tests/lem/**", "lakefile.*"]
        second = ["tests/lem/*.lem", "tests/data/dir/**", "examples/empty/**"]
        scan = guard.ReadScan(self.root)
        expected = guard.covered_reads(self.root, first)
        self.assertIn("Probe/New.lean", expected)
        self.assertEqual(scan.covered_reads(first), expected)
        self.assertEqual(scan.covered_reads(second), guard.covered_reads(self.root, second))
        self.assertEqual(scan.covered_reads(["docs/**"]), {})
        self.assertEqual(scan.covered_reads(first), expected)
        (self.root / "Probe/Reader.lean").write_text('def path := "docs/guide.md"\n')
        self.assertIn("docs/guide.md", guard.covered_reads(self.root, ["docs/**"]))

    def test_files_lake_never_reads_pass(self):
        self.assertEqual(self.found("docs/**", "tests/lem/*.py", "tests/hol4/*.sh",
                                    "tests/lem/Driver.lean", "specs/wit/*.md"), set())

    def test_lake_globs_star_includes_the_module_plus_strict_submodules(self):
        # `A.*` is A and its submodules; `A.+` only its submodules (Lake, check-layout.sh).
        self.assertEqual(self.paths("Wide/Top.lean"), {"Wide/Top.lean"})
        self.assertEqual(self.paths("Wide/Top/**"), {"Wide/Top/Child.lean"})
        self.assertEqual(self.paths("Wide/Sub.lean"), set())
        self.assertEqual(self.paths("Wide/Sub/**"), {"Wide/Sub/Child.lean"})

    def test_a_module_under_an_exclusion_fails(self):
        self.assertEqual(self.found("tests/lem/*.lean"),
                         {("tests/lem/*.lean", "tests/lem/Kernel.lean")})
        self.assertEqual(self.paths("examples/rooted/**"), {"examples/rooted/Rooted/Main.lean"})
        self.assertEqual(self.paths("tools/**"), {"tools/tool/Tool.lean"})
        # A library with globs keeps its default root, its own name.
        self.assertEqual(self.paths("examples/named/**"), {"examples/named/Named/Part.lean"})

    def test_lake_configuration_and_toolchain_files_are_inputs(self):
        self.assertEqual(self.paths("*.toml"), {"lakefile.toml", "policy.toml"})
        self.assertEqual(self.paths("lean-toolchain"), {"lean-toolchain"})
        # Absent files match too, as `git diff` would once they are added.
        self.assertEqual(self.paths("lakefile.*", "lake-manifest.json"),
                         {"lakefile.toml", "lakefile.lean", "lake-manifest.json"})

    def test_an_included_file_under_an_exclusion_fails(self):
        self.assertEqual(self.found("tests/lem/*.lem", "tests/hol4/**"),
                         {("tests/lem/*.lem", "tests/lem/fixture.lem"),
                          ("tests/hol4/**", "tests/hol4/data.bin")})

    def test_includes_in_comments_or_hand_run_drivers_do_not_count(self):
        covered = self.paths("tests/lem/**")
        self.assertIn("tests/lem/fixture.lem", covered)
        for path in ("tests/lem/only-a-comment.lem", "tests/lem/nested.lem",
                     "tests/lem/driver-only.lem"):
            self.assertNotIn(path, covered)

    def test_an_untracked_included_file_still_fails(self):
        (self.root / "Probe/Generated.lean").write_text(
            'def g := include_str "../tests/lem/generated.txt"\n', encoding="utf-8")
        subprocess.run(["git", "-C", str(self.root), "add", "Probe/Generated.lean"], check=True)
        self.assertIn("tests/lem/generated.txt", self.paths("tests/lem/**"))

    def test_files_named_by_other_elaboration_readers_are_inputs(self):
        self.assertEqual(self.paths("tests/data/*.bin"), {"tests/data/p0.bin"})
        # A directory a module names counts as a whole.
        self.assertEqual(self.paths("tests/data/dir/**"), {"tests/data/dir/scope-probe"})

    def test_git_pathspec_semantics_for_paths_git_does_not_track(self):
        for glob in ("tests/lem", "tests/lem/", "t[a-z]sts/lem/*.txt", "t[!x]sts/lem/*.txt",
                     "t[^x]sts/lem/*.txt", "tests/lem/gen\\erated.txt"):
            (self.root / "Probe/Generated.lean").write_text(
                'def g := include_str "../tests/lem/generated.txt"\n', encoding="utf-8")
            subprocess.run(["git", "-C", str(self.root), "add", "Probe/Generated.lean"],
                           check=True)
            self.assertIn("tests/lem/generated.txt", self.paths(glob), glob)
        self.assertNotIn("tests/lem/generated.txt", self.paths("t[!e]sts/lem/*.txt"))
        self.assertNotIn("tests/lem/generated.txt", self.paths("tests/le*"))

    def test_needs_inputs_respect_extension_filters(self):
        self.assertEqual(self.paths("tests/fixtures/**"), {"tests/fixtures/pinned.json"})
        self.assertEqual(self.found("**/*.md") - {("**/*.md", "specs/patterned/README.md")},
                         {("**/*.md", "examples/blobs/README.md")})
        self.assertEqual(self.paths("specs/wit/**"), {"specs/wit/io.wit", "specs/wit/scope-probe.wit",
                                                      "specs/wit/scope-probe/scope-probe.wit"})

    def test_an_extension_filter_that_is_no_list_keeps_every_file(self):
        self.assertIn("specs/patterned/README.md", self.paths("**/*.md"))

    def test_an_unnormalized_untracked_input_file_is_found(self):
        self.assertEqual(self.paths("gen/**"), {"gen/data.json"})

    def test_an_empty_input_dir_is_guarded(self):
        self.assertEqual(self.paths("examples/empty/**"), {"examples/empty/scope-probe",
                                                           "examples/empty/scope-probe/scope-probe"})

    def test_allow_accepts_one_covered_input_and_must_stay_needed(self):
        self.assertEqual(self.run_guard("docs/**").returncode, 0)
        self.assertEqual(self.run_guard("examples/blobs/*.md").returncode, 1)
        allowed = self.run_guard("--allow", "./examples/blobs/README.md", "--",
                                 "examples/blobs/*.md")
        self.assertEqual(allowed.returncode, 0, allowed.stderr)
        stale = self.run_guard("--allow", "examples/blobs/README.md", "--", "docs/**")
        self.assertEqual(stale.returncode, 1)
        self.assertIn("drop the allowance", stale.stderr)

    def test_a_file_an_executable_reads_when_it_runs_counts(self):
        # The guard cannot tell a run-time read from a build-time one; a check recipe may run
        # the executable (sqlelf-check reads policy.toml), so neither may be excluded.
        self.assertEqual(self.paths("policy.toml"), {"policy.toml"})

    def test_allowed_inputs_are_not_attributed(self):
        self.assertEqual(guard.violations(self.root, ["examples/blobs/*.md", "docs/**"],
                                          allow={"examples/blobs/README.md"}), [])


class LakeShapes(Fixture):
    files = {
        "lakefile.toml": """
name = "shapes"
srcDir = "src"

[[lean_lib]]
name = "Lib"
srcDir = "lib"

[[input_dir]]
name = "everything"
path = "."
filter = { extension = ["dat"] }

[[require]]
name = "local"
path = "vendor/local"
""",
        "src/lib/Lib.lean": "module\n",
        "Lib.lean": "-- outside the package srcDir\n",
        "notes.dat": "x",
        "notes.txt": "x",
        "vendor/local/Local.lean": "module\n",
    }

    def test_a_repository_without_includes_or_literals(self):
        self.assertEqual(self.found("notes.txt"), set())

    def test_the_package_srcdir_joins_each_target_srcdir(self):
        self.assertEqual(self.paths("src/**"), {"src/lib/Lib.lean"})
        self.assertEqual(self.paths("Lib.lean"), set())

    def test_an_input_dir_at_the_root(self):
        self.assertEqual(self.paths("*.dat"), {"notes.dat", "scope-probe.dat"})

    def test_a_path_dependency_is_read_whole(self):
        self.assertEqual(self.paths("vendor/**"), {"vendor/local/Local.lean",
                                                  "vendor/local/scope-probe",
                                                  "vendor/local/scope-probe/scope-probe"})

    def test_a_lakefile_lean_cannot_be_modelled(self):
        (self.root / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
        self.assertEqual(self.paths("docs/**"), {"lakefile.lean"})


class ExplorerReplay(Fixture):
    script = "tools/compiler-explorer/replay.sh"
    unit_path = "tools/compiler-explorer/tests/test_cexplorer.py"
    config = LAKEFILE + """
[[lean_exe]]
name = "cexplorer-export"
needs = ["compilerExplorerTools"]

[[input_dir]]
name = "compilerExplorerTools"
path = "tools/compiler-explorer"
filter = { extension = ["py", "sh"] }
"""
    files = FILES | {"lakefile.toml": config, script: "true", unit_path: "pass"}

    def setUp(self):
        super().setUp()
        self.base = guard.run_git(self.root, "write-tree").strip()
        (self.root / self.script).write_text("exit 0")

    def selected(self):
        result = self.run_guard("--explorer-base", self.base, "--", "docs/**")
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def test_replay_inputs_and_docs_select_the_exporter(self):
        self.assertEqual(self.selected(), "cexplorer-export")
        (self.root / self.unit_path).write_text("print(1)")
        (self.root / "docs/guide.md").write_text("replay")
        self.assertEqual(self.selected(), "cexplorer-export")
        (self.root / self.script).write_text(self.files[self.script])
        self.assertEqual(self.selected(), "cexplorer-export")
        self.assertEqual(self.paths(self.script, self.unit_path), {self.script, self.unit_path})

    def test_other_inputs_still_go_through_normal_scope(self):
        for path in ["Probe/Reader.lean", "lean-toolchain", "tools/compiler-explorer/new.sh"]:
            with self.subTest(path=path):
                f = self.root / path
                f.write_text("changed")
                self.assertEqual(self.selected(), "")
                if path in self.files:
                    f.write_text(self.files[path])
                else:
                    f.unlink()
        (self.root / self.unit_path).unlink()
        self.assertEqual(self.selected(), "")

    def test_changed_ownership_or_another_reader_uses_normal_scope(self):
        for path, content in [
            ("Probe/Reader.lean", 'def s := include_str "../tools/compiler-explorer/replay.sh"'),
            ("lakefile.toml", self.config.replace('"py", "sh"', '"py"')),
            ("lakefile.toml", self.config.replace('name = "Probe"',
                                                  'name = "Probe"\nneeds = ["compilerExplorerTools"]')),
        ]:
            with self.subTest(path=path):
                (self.root / path).write_text(content)
                guard.run_git(self.root, "add", path)
                self.base = guard.run_git(self.root, "write-tree").strip()
                self.assertEqual(self.selected(), "")
                (self.root / path).write_text(self.files[path])
                guard.run_git(self.root, "add", path)


class Lexing(Fixture):
    files = {
        "lakefile.toml": 'name = "lexing"\n\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n',
        "notes.txt": "x",
        "P/Flags.lean": '/-- Output of `tool --print-tm x`. -/\n'
                        'def a := include_str "../fixtures/after-flag.txt"\n',
        "P/Quote.lean": '/-- An "unmatched quote. -/\n'
                        'def b := include_str "../fixtures/after-quote.txt"\n',
        "P/Raw.lean": 'def r := r#"an odd " quote"#\n'
                      'def c := include_str "../fixtures/after-raw.txt"\n'
                      '/- nested /- -- "x -/ still a comment -/\n'
                      'def d := include_str "../fixtures/after-nested.txt"\n',
        "P/Multiline.lean": 'def m := include_str\n  "../fixtures/untracked-multiline.txt"\n',
        "P/Dots.lean": 'def s := "a.b".splitOn "."\ndef t := ["./", "..", "../"]\n',
        "P/Odd.lean": '-- include_str ".."\n-- include_str ".git/HEAD"\n'
                      'def e := include_str "foo/.git"\ndef f := include_str "../a/.GIT/b"\n'
                      'def g := include_str ".."\n',
    }

    def test_strings_and_includes_after_comments_and_raw_strings(self):
        self.assertEqual(self.paths("fixtures/**"), {
            "fixtures/after-flag.txt", "fixtures/after-quote.txt", "fixtures/after-raw.txt",
            "fixtures/after-nested.txt", "fixtures/untracked-multiline.txt"})

    def test_the_lexer_reads_comments_raw_strings_and_multiline_includes(self):
        strings, includes = guard.lex('/-- a --flag "x -/ def a := r##"q "# "##\n'
                                      '/- /- -/ "y" -/ include_bytes\n  "z.bin" -- "w"\n')
        self.assertEqual(strings, {'q "# ', "z.bin"})
        self.assertEqual(includes, ["z.bin"])

    def test_paths_git_cannot_track_match_nothing_and_do_not_crash(self):
        self.assertEqual(self.found("**/.git/**", "foo", "a/**", "docs/**"), set())

    def test_dot_literals_name_no_directory(self):
        self.assertEqual(self.found("scope-probe", "[m-z]*", "P/scope-probe"), set())


def workflow_exclusions(root):
    workflow = (root / ".github/workflows/ci-lean.yml").read_text(encoding="utf-8")

    def block(key):
        match = re.search(rf"^(\s*){key}: >-\n((?:\1  .*\n)+)", workflow, re.M)
        return " ".join(line.strip() for line in match.group(2).splitlines())

    return block("SCOPE_WORKFLOW_EXCLUSIONS"), block("PYTHON_SOURCE_CHECK_INPUTS")


def ci_exclusions(root):
    """The SCOPE_EXCLUDE globs and SCOPE_EXCLUDE_ALLOW paths `make scope` sees in ci-lean.yml's
    jobs: the Makefile's, plus the workflow's --eval additions."""
    extra = " ".join(workflow_exclusions(root))
    assert extra.startswith("scope: SCOPE_EXCLUDE += "), extra[:40]
    out = subprocess.run(
        ["make", "-s", "-C", str(root), "-f", "Makefile", "-f", "-",
         f"--eval={extra.replace('scope:', 'scope-exclusions:', 1)}", "scope-exclusions"],
        input="scope-exclusions:\n\t@printf '%s\\n' $(SCOPE_EXCLUDE) -- $(SCOPE_EXCLUDE_ALLOW)\n",
        capture_output=True, text=True, check=True).stdout.split("\n--\n")
    return out[0].split(), out[1].split()


def makefile_exclusions(root):
    """The SCOPE_EXCLUDE globs and SCOPE_EXCLUDE_ALLOW paths of a plain `make scope`."""
    out = subprocess.run(
        ["make", "-s", "-C", str(root), "-f", "Makefile", "-f", "-", "scope-exclusions"],
        input="scope-exclusions:\n\t@printf '%s\\n' $(SCOPE_EXCLUDE) -- $(SCOPE_EXCLUDE_ALLOW)\n",
        capture_output=True, text=True, check=True).stdout.split("\n--\n")
    return out[0].split(), out[1].split()


def admission_rules(root):
    """Only positive string rules, *, whole-component ** and one list of literals."""
    filters = (root / ".github/paths-filter.yml").read_text(encoding="utf-8")
    for name in ("lean", "wax-full-text"):
        block, = re.findall(rf"^{name}:\n((?:  .*\n)+)", filters, re.M)
        for line in block.splitlines():
            if line.strip().startswith("#"):
                continue
            # Git's :(glob) matches path components, including dotfiles. Expand only literal alternatives.
            rule = re.fullmatch(r"  - '([\w./*-]+)(?:\{([\w-]+(?:,[\w-]+)+)\}([\w./*-]*))?'", line)
            if not rule:
                raise ValueError(f"unsupported {name} rule: {line}")
            prefix, choices, suffix = rule.groups("")
            for choice in choices.split(","):
                pattern = prefix + choice + suffix
                if any("**" in part and part != "**" for part in pattern.split("/")):
                    raise ValueError(f"unsupported globstar: {pattern}")
                yield pattern


class RepositoryExclusions(unittest.TestCase):
    """CI must admit checked inputs before `make scope` can select consumers."""

    def test_declared_inputs_select_lean(self):
        root = HERE.parent
        rules = list(admission_rules(root))
        self.assertIn("tools/**", rules)
        self.assertIn("scripts/**", rules)
        _, inputs = workflow_exclusions(root)
        guides = {p for p in inputs.split() if p.startswith("docs/") and p.endswith(".md")}
        lake = guard.Lake(tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8")))
        required = (set(inputs.split()) - guides) | set(lake.probes()) | set(guard.CONFIG)
        tracked = set(guard.git(root, "ls-files", "-z"))
        admitted = guard.listed(root, [r for r in rules if "*" in r], required - tracked)
        admitted.update(r for r in rules if "*" not in r)
        self.assertFalse(guides & admitted)
        for path in tracked - admitted:
            if lake.needs(path) or (path.endswith(".lean") and lake.owner(path)):
                required.add(path)

        # Literal test files and directories (including loops and discovery).
        # Skip the two opt-in recipes. A second reference elsewhere still counts.
        make = (root / "Makefile").read_text(encoding="utf-8").replace("\\\n", " ")
        make = re.sub(r"^(ecmascript-differential|html-browser-conformance):\n\t.*", "", make, flags=re.M)
        refs = {p.rstrip("/") for line in make.splitlines() if not line.startswith(("#", "SCOPE_EXCLUDE"))
                for p in re.findall(r"(?<![\w./-])tests/[\w./-]+", line)}
        # Standalone fixtures embed data relative to the source file or
        # read it by a literal path from the repository root. Inspect only
        # the registered paths, using the exclusion audit's Lean lexer.
        query = "inputs:;@printf '%s\\n' $(sort $(fixture-inputs))"
        fixtures = subprocess.check_output(
            ["make", "-s", "--eval=" + query, "inputs"], cwd=root, text=True).splitlines()
        for source in tracked.intersection(fixtures):
            literals = guard.code_strings((root / source).read_text(encoding="utf-8"))
            folder = str(Path(source).parent)
            required.update(tracked.intersection(literals))
            required.update(tracked.intersection(guard.join(folder, s) for s in literals))
        # tla-import-check reads the models and checksum sets, not the oracle generators.
        quint = "tests/semantics/tla-quint"
        refs.discard(quint)
        refs.update(f"{quint}/{p}" for p in ("*.lean", "*.tla", ".gitattributes"))
        for name in ("SHA256SUMS", "CallFair.sha256"):
            required.add(f"{quint}/{name}")
            for row in (root / quint / name).read_text(encoding="utf-8").splitlines():
                required.add(f"{quint}/{row.split(maxsplit=1)[1]}")
        required.update(guard.listed(root, sorted(refs), set()))
        self.assertEqual(sorted(required - admitted), [], "checked paths missing from CI filters")

    def test_ghidra_handoff_exclusions_keep_proofs_and_unknown_inputs(self):
        root = HERE.parent
        adapters = {"tools/ghidra-varint/auto-pv/sleigh.py",
                    "tools/ghidra-varint/auto-vp/test_calls.py",
                    "tools/ghidra-varint/chain/sample.S",
                    "tools/ghidra-varint/chain/test_chain.py"}
        kept = {"Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean",
                "Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Checks.lean",
                "tools/ghidra-varint/length.hex", "tools/ghidra-varint/auto-vp/Main.lean",
                "tools/ghidra-varint/chain/new.py"}
        globs, _ = ci_exclusions(root)
        self.assertEqual(guard.matched(root, [globs], adapters | kept), [adapters])


class RepositoryReadPolicies(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Both policies audit the same checkout; only their exclusions and allowances differ.
        cls.scan = guard.ReadScan(HERE.parent)
        cls.addClassCleanup(delattr, cls, "scan")

    def test_makefile_exclusions_cover_no_lake_input(self):
        globs, allow = makefile_exclusions(HERE.parent)
        self.assertTrue({"tests/lem/**", "tests/hol4/**", "tests/isabelle/**"} <= set(globs))
        self.assertNotIn("policy.toml", globs)
        self.assertEqual(set(self.scan.covered_reads(globs)), set(allow))

    def test_ci_exclusions_cover_no_lake_input(self):
        globs, allow = ci_exclusions(HERE.parent)
        self.assertGreater(len(globs), 100)
        self.assertTrue({".github/workflows/ci-lean.yml", "tools/python-source/source_ast.py"}
                        <= set(globs))
        self.assertEqual(set(self.scan.covered_reads(globs)), set(allow))


if __name__ == "__main__":
    unittest.main()
