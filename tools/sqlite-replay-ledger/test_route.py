import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import route

LAKEFILE = """\
[[lean_lib]]
name = "Silmaril"
globs = ["Silmaril.+"]

[[lean_lib]]
name = "Records"
globs = ["Silmaril.Records.+"]
needs = ["records"]

[[input_dir]]
name = "records"
path = "data/records"

[[lean_exe]]
name = "sqlite-propose"
root = "Propose"
srcDir = "tools/sqlite-propose"
"""

BASE = {
    "lakefile.toml": LAKEFILE,
    "lean-toolchain": "leanprover/lean4:v4.0.0\n",
    route.ROOTS: "# roots\nSilmaril.Elf.Root\nPropose\n",
    "Silmaril/Elf/Root.lean": "module\n\npublic import Silmaril.Core.Dep\nimport Silmaril.Records.Load\n",
    "Silmaril/Core/Dep.lean": 'module\n\ndef bytes := include_bytes "fixture.bin"\n',
    "Silmaril/Core/fixture.bin": "bytes\n",
    "Silmaril/Records/Load.lean": "module\n",
    "data/records/a.json": "{}\n",
    "tools/sqlite-propose/Propose.lean": "import Silmaril.Core.Dep\n",
    "tools/sqlite-replay-ledger/replay.py": "run('scripts/check-table.py', 'data/fixtures', 'data')\n",
    "scripts/check-table.py": "print('table')\n",
    "data/fixtures/a.csv": "a\n",
    "data/other.csv": "b\n",
    "Silmaril/Other/Unrelated.lean": "module\n",
    "Silmaril/Elf/SqliteOld/Thms.lean": "module\n",
    "docs/notes.md": "notes\n",
}


class Repo:
    def __init__(self, root):
        self.root = root
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "test@example.com")
        self.git("config", "user.name", "test")
        self.write(BASE)
        self.base = self.commit()

    def git(self, *args):
        return subprocess.run(["git", "-C", self.root, *args], check=True,
                              capture_output=True, text=True).stdout.strip()

    def write(self, files):
        for path, text in files.items():
            target = Path(self.root, path)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "change")
        return self.git("rev-parse", "HEAD")

    def change(self, write=(), remove=(), rename=()):
        self.git("checkout", "-q", "--detach", self.base)
        self.write(dict(write))
        for path in remove:
            self.git("rm", "-q", path)
        for old, new in rename:
            Path(self.root, new).parent.mkdir(parents=True, exist_ok=True)
            self.git("mv", old, new)
        return route.route(self.base, self.commit(), self.root)


class RouteTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Repo(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def assertFull(self, reasons, text):
        self.assertTrue(any(text in reason.replace('"', "") for reason in reasons), reasons)

    def test_unrelated_changes_skip(self):
        self.assertEqual(self.repo.change(write={"docs/notes.md": "more\n",
                                                 "Silmaril/Other/Unrelated.lean": "module\n-- x\n"}), [])

    def test_added_module_outside_closure_in_replay_directory_skips(self):
        # The alerted #7613 shape: new modules under a SQLite directory that nothing imports.
        self.assertEqual(self.repo.change(write={"Silmaril/Elf/SqliteNew/Thms.lean": "module\n"}), [])

    def test_added_module_imported_by_closure_runs(self):
        self.assertFull(self.repo.change(write={
            "Silmaril/Elf/SqliteNew/Thms.lean": "module\n",
            "Silmaril/Core/Dep.lean": "module\nimport Silmaril.Elf.SqliteNew.Thms\n",
        }), "Silmaril/Elf/SqliteNew/Thms.lean: in the replay's import closure")

    def test_modified_closure_module_outside_old_filter_runs(self):
        self.assertFull(self.repo.change(write={"Silmaril/Core/Dep.lean": "module\n-- x\n"}),
                        "M Silmaril/Core/Dep.lean: in the replay's import closure")

    def test_executable_root_in_source_directory_runs(self):
        self.assertFull(self.repo.change(write={"tools/sqlite-propose/Propose.lean": "-- x\n"}), "Propose.lean")

    def test_deleted_closure_module_runs(self):
        self.assertFull(self.repo.change(remove=["Silmaril/Records/Load.lean"]),
                        "D Silmaril/Records/Load.lean: in the replay's import closure")

    def test_renamed_closure_module_checks_old_name(self):
        reasons = self.repo.change(rename=[("Silmaril/Core/Dep.lean", "Silmaril/Moved/Dep.lean")])
        self.assertFull(reasons, "D Silmaril/Core/Dep.lean")

    def test_rename_into_replay_directory_checks_new_name(self):
        reasons = self.repo.change(rename=[("docs/notes.md", "tools/sqlite-replay-ledger/notes.md")])
        self.assertFull(reasons, "A tools/sqlite-replay-ledger/notes.md: replay workflow")

    def test_modified_or_deleted_module_in_old_filter_runs(self):
        self.assertFull(self.repo.change(write={"Silmaril/Elf/SqliteOld/Thms.lean": "module\n-- x\n"}),
                        "in a replay module directory")
        self.assertFull(self.repo.change(remove=["Silmaril/Elf/SqliteOld/Thms.lean"]),
                        "in a replay module directory")

    def test_non_lean_file_in_replay_directory_runs(self):
        self.assertFull(self.repo.change(write={"Silmaril/Elf/SqliteNew/data.bin": "x\n"}),
                        "in a replay module directory")

    def test_included_file_runs(self):
        self.assertFull(self.repo.change(write={"Silmaril/Core/fixture.bin": "changed\n"}),
                        "read by a module in the replay's closure")

    def test_needs_input_of_closure_library_runs(self):
        self.assertFull(self.repo.change(write={"data/records/b.json": "{}\n"}),
                        "read by a module in the replay's closure")

    def test_configuration_runs(self):
        for path in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            text = LAKEFILE + "\n" if path == "lakefile.toml" else "changed\n"
            self.assertFull(self.repo.change(write={path: text}), f"{path}: Lake configuration")

    def test_drivers_workflow_and_roots_run(self):
        for path in ("tools/sqlite-replay-ledger/replay.py", ".github/workflows/sqlite-replay-ledger.yml",
                     "tools/sqlite-anything/new.sh", "examples/sqlite-source-spec/x.lean",
                     "tests/cfront/word-diamond/check.sh", "corpus/elf/sqlite/x.so"):
            self.assertFull(self.repo.change(write={path: "changed\n"}), path)
        self.assertFull(self.repo.change(write={route.ROOTS: "Silmaril.Other.Unrelated\n"}), route.ROOTS)

    def test_root_added_in_head_counts(self):
        reasons = self.repo.change(write={route.ROOTS: BASE[route.ROOTS] + "Silmaril.Other.Unrelated\n",
                                          "Silmaril/Other/Unrelated.lean": "module\n-- x\n"})
        self.assertFull(reasons, "M Silmaril/Other/Unrelated.lean: in the replay's import closure")

    def test_files_and_directories_named_by_drivers_run(self):
        self.assertFull(self.repo.change(write={"scripts/check-table.py": "print(1)\n"}),
                        "scripts/check-table.py: named by a replay driver")
        self.assertFull(self.repo.change(write={"data/fixtures/new.csv": "c\n"}),
                        "data/fixtures/new.csv: named by a replay driver")
        # A one-component directory name is too coarse to route on.
        self.assertEqual(self.repo.change(write={"data/other.csv": "c\n"}), [])

    def test_large_diff_has_no_file_limit(self):
        many = {f"docs/many/{i}.md": "x\n" for i in range(400)}
        self.assertEqual(self.repo.change(write=many), [])
        reasons = self.repo.change(write={**many, "Silmaril/Core/Dep.lean": "module\n-- x\n"})
        self.assertFull(reasons, "Silmaril/Core/Dep.lean")

    def test_unexpected_diff_output_is_rejected(self):
        self.assertEqual(route.parse("M\0a\0D\0b\0"), [("M", "a"), ("D", "b")])
        for output in ("M\0a", "M\0a\0b\0", "U\0a\0", "R100\0a\0b\0"):
            with self.assertRaises(ValueError):
                route.parse(output)

    def test_failures_select_the_replay(self):
        script = Path(route.__file__)
        with tempfile.NamedTemporaryFile("r") as out:
            env = dict(os.environ, GITHUB_OUTPUT=out.name)
            run = subprocess.run([sys.executable, "-I", script, "--root", self.repo.root,
                                  "--base", "0" * 40, "--head", "HEAD"],
                                 env=env, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("Routing failed", run.stdout)
            self.assertEqual(Path(out.name).read_text(), "full=true\n")
        self.repo.write({route.ROOTS: "# none\n"})
        head = self.repo.commit()
        with self.assertRaisesRegex(ValueError, "names no module"):
            route.decide([], route.Tree(head, self.repo.root), route.Tree(head, self.repo.root))

    def test_skip_writes_false(self):
        self.repo.change(write={"docs/notes.md": "more\n"})
        with tempfile.NamedTemporaryFile("r") as out:
            env = dict(os.environ, GITHUB_OUTPUT=out.name)
            subprocess.run([sys.executable, "-I", Path(route.__file__), "--root", self.repo.root,
                            "--base", self.repo.base, "--head", "HEAD"], env=env, check=True,
                           capture_output=True)
            self.assertEqual(Path(out.name).read_text(), "full=false\n")

    def test_untrusted_paths_print_inertly(self):
        path = "tools/sqlite-x/::set-output name=full::false\n::error::```<img src=x>`[a](b)*_~|&.sh"
        reasons = self.repo.change(write={path: "x\n"})
        self.assertEqual(len(reasons), 1, reasons)
        line = reasons[0]
        self.assertTrue(line.startswith('A "tools/sqlite-x/'), line)
        self.assertNotIn("\n", line)
        for text in (":", "`", "<", ">", "~", "&"):
            self.assertNotIn(text, line.split(": ")[0])
        self.assertEqual(route.json.loads(line[2:line.index('": ') + 1]), path)

    def test_check_built(self):
        log = "✔ [1/9] Built Silmaril.Core.Dep (1s)\n✔ [2/9] Built Mathlib.Logic.Basic:c.o (1s)\n"
        built, outside = route.check_built(log, self.repo.base, self.repo.root)
        self.assertEqual((built, outside), ({"Silmaril.Core.Dep"}, []))
        log += "✔ [3/9] Built Silmaril.Other.Unrelated (1s)\n"
        self.assertEqual(route.check_built(log, self.repo.base, self.repo.root)[1],
                         ["Silmaril.Other.Unrelated"])
        with self.assertRaisesRegex(ValueError, "no workspace module"):
            route.check_built("✔ Built Mathlib.Logic.Basic\n", self.repo.base, self.repo.root)


if __name__ == "__main__":
    unittest.main()
