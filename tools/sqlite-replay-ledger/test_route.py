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

    def change(self, write=(), remove=(), rename=(), executable=(), symlink=()):
        self.git("checkout", "-q", "--detach", self.base)
        self.write(dict(write))
        for path in executable:
            os.chmod(Path(self.root, path), 0o755)
        for path, target in symlink:
            Path(self.root, path).parent.mkdir(parents=True, exist_ok=True)
            os.symlink(target, Path(self.root, path))
        for path in remove:
            self.git("rm", "-q", path)
        for old, new in rename:
            Path(self.root, new).parent.mkdir(parents=True, exist_ok=True)
            self.git("mv", old, new)
        return route.route(self.base, self.commit(), self.root)


# The alerted #7613 shape: a new module under a SQLite directory that the replay does not read.
NEW = {"Silmaril/Elf/SqliteNew/Thms.lean": "module\n"}
README = "Silmaril/Elf/SqliteNew/README.md"


class RouteTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Repo(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def assertFull(self, reasons, text):
        self.assertTrue(any(text in reason.replace('"', "") for reason in reasons), reasons)

    def test_new_unread_module_skips(self):
        self.assertEqual(self.repo.change(write=NEW), [])

    def test_new_unread_module_with_unrelated_changes_skips(self):
        self.assertEqual(self.repo.change(write={**NEW, "docs/notes.md": "more\n",
                                                 "Silmaril/Other/Unrelated.lean": "module\n-- x\n",
                                                 "data/other.csv": "c\n"}), [])

    def test_new_unread_readme_skips_alone_or_with_new_modules(self):
        self.assertEqual(self.repo.change(write={README: "guide\n"}), [])
        self.assertEqual(self.repo.change(write={**NEW, README: "guide\n", "docs/notes.md": "more\n"}), [])

    def test_readme_consumed_by_closure_or_driver_runs(self):
        reasons = self.repo.change(write={README: "guide\n", "Silmaril/Core/Dep.lean":
                                          'module\ndef guide := include_str "../Elf/SqliteNew/README.md"\n'})
        self.assertFull(reasons, README + ": read by a module")
        reasons = self.repo.change(write={README: "guide\n", "tools/sqlite-propose/run.sh":
                                          "ls Silmaril/Elf/SqliteNew\n"})
        self.assertFull(reasons, README + ": named by a replay driver")

    def test_only_new_regular_module_readmes_qualify(self):
        for path in ("Silmaril/Elf/SqliteNew/notes.md", "Silmaril/Elf/Sqlite-New/README.md",
                     "tools/sqlite-propose/README.md"):
            self.assertFull(self.repo.change(write={**NEW, path: "guide\n"}), path)
        self.assertFull(self.repo.change(symlink=[(README, "Thms.lean")]), README)
        self.assertFull(self.repo.change(write={README: "guide\n"}, executable=[README]), README)
        self.repo.change(write={README: "guide\n"})
        self.repo.base = self.repo.git("rev-parse", "HEAD")
        self.assertFull(self.repo.change(write={README: "edit\n"}), README)
        self.assertFull(self.repo.change(remove=[README]), README)

    def test_change_without_filtered_addition_runs(self):
        self.assertFull(self.repo.change(write={"docs/notes.md": "more\n"}), "no new module or README.md")
        self.assertFull(self.repo.change(), "no new module or README.md")

    def test_new_module_mixed_with_any_replay_input_runs(self):
        for path, text in (("lakefile.toml", LAKEFILE + "\n"), ("lean-toolchain", "x\n"),
                           ("Silmaril/Core/Dep.lean", "module\n-- x\n"),
                           ("Silmaril/Core/fixture.bin", "x\n"), ("data/records/b.json", "{}\n"),
                           ("scripts/check-table.py", "x\n"), ("data/fixtures/b.csv", "x\n"),
                           ("tests/cfront/word-diamond/check.sh", "x\n"), ("tools/sqlite-other/x.sh", "x\n"),
                           ("Silmaril/Elf/SqliteOld/Thms.lean", "module\n-- x\n"),
                           ("Silmaril/Elf/SqliteNew/data.bin", "x\n")):
            self.assertFull(self.repo.change(write={**NEW, README: "guide\n", path: text}), path)

    def test_irregular_new_files_under_the_filter_run(self):
        self.assertFull(self.repo.change(write=NEW, executable=NEW), "SqliteNew/Thms.lean")
        self.assertFull(self.repo.change(symlink=[("Silmaril/Elf/SqliteNew/Thms.lean", "../../Core/Dep.lean")]),
                        "SqliteNew/Thms.lean")
        self.assertFull(self.repo.change(write={"Silmaril/Elf/SqliteNew/Not-A-Name.lean": "module\n"}),
                        "Not-A-Name.lean")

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
        self.assertEqual(self.repo.change(write={**NEW, "data/other.csv": "c\n"}), [])

    def test_large_diff_has_no_file_limit(self):
        many = {f"docs/many/{i}.md": "x\n" for i in range(400)}
        self.assertEqual(self.repo.change(write={**many, **NEW}), [])
        reasons = self.repo.change(write={**many, **NEW, "Silmaril/Core/Dep.lean": "module\n-- x\n"})
        self.assertFull(reasons, "Silmaril/Core/Dep.lean")

    def test_unexpected_diff_output_is_rejected(self):
        entry = ":100644 100644 1234567 89abcde M\0a\0:000000 100644 0000000 1234567 A\0b\0"
        self.assertEqual(route.parse(entry), [("M", "a", "100644"), ("A", "b", "100644")])
        for output in (":100644 100644 1234567 89abcde M\0a", "M\0a\0", ":100644 100644 1 2 U\0a\0",
                       ":100644 100644 1 2 R100\0a\0b\0", ":100644 100644 1 2 C\0a\0"):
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
            route.route(head, head, self.repo.root)

    def test_skip_writes_false(self):
        self.repo.change(write=NEW)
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

    def test_unrecognized_import_or_duplicate_module_selects_the_replay(self):
        self.repo.write({"Silmaril/Core/Dep.lean": "module\n\nimport Silmaril.A Silmaril.B\n"})
        head = self.repo.commit()
        with self.assertRaisesRegex(ValueError, "unrecognized import"):
            route.route(self.repo.base, head, self.repo.root)
        self.repo.git("checkout", "-q", "--detach", self.repo.base)
        self.repo.write({"tools/sqlite-propose/Silmaril/Core/Dep.lean": "module\n"})
        head = self.repo.commit()
        with self.assertRaisesRegex(ValueError, "maps to"):
            route.route(self.repo.base, head, self.repo.root)

    def test_header_forms(self):
        route.check_header("x", "/- doc\n import not header -/\nmodule\n-- c\npublic meta import all A.B\n"
                                "import «C».D -- why\nprelude\n\npublic section\nimport words in prose\n")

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
