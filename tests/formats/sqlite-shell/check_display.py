"""Compare CLI display bytes separately from the JSON session on Linux x86-64.

Run from the repository root with the pinned Lean toolchain.

    lake build --wfail sqlite_lean +Silmaril.Formats.Sqlite.Shell.Display.Defs:c.o
    python3 -IB tests/formats/sqlite-shell/check_display.py
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import CORPUS, ROOT, SHELL, oracle


def check_cli(directory):
    # Reuse the shell and library hash checks, but bypass the text-mode runner.
    oracle(directory)
    query = 'SELECT "a,b", "a|b", "q""λ", id, rowid FROM t ORDER BY id;'
    empty = "SELECT * FROM t WHERE rowid=0;"
    # Separate fields exercise each ASCII byte's CSV quoting decision.
    ascii_rows = ",".join("('" + chr(i).replace("'", "''") + "')" for i in range(1, 128))
    args = [
        'CREATE TABLE t(Id INTEGER PRIMARY KEY, "a,b" TEXT, "a|b" TEXT, "q""λ" TEXT);',
        """INSERT INTO t VALUES
          (-9223372036854775808, '', NULL, 'a"b'),
          (1, 'comma,', 'pipe|', 'semi;'),
          (2, 'a''b', ' spaced ', 'λ'),
          (3, 'a\tb', 'a\nb', 'a\r\nb'),
          (4, 'x\ry', 'back\\slash', '007'),
          (9223372036854775807, '\x7f', 'plain', 'λ\x1bλ');""",
        query, ".headers on", empty, query,
        ".separator ,", query, ".mode list", query,
        ".mode csv", empty, query, ".headers off", query,
        ".headers on", ".separator |", query, ".mode csv", query,
        '.separator ";"', query, '.separator "\\t"', query,
        '.separator ","', query, '.separator "|"', query,
        ".mode list", query, ".headers off", query,
        'CREATE TABLE chars("a\x1bb\r\nc\td\re" TEXT);',
        f"INSERT INTO chars VALUES {ascii_rows};",
        ".headers on", "SELECT * FROM chars;", ".mode csv", "SELECT * FROM chars;",
    ]
    # Complete arguments preserve embedded CRLF in SQL literals in both engines.
    ref = subprocess.run(
        [CORPUS / "sqlite3", "-batch", "-safe", "-init", "/dev/null", ":memory:", *args],
        env=os.environ | {"LD_LIBRARY_PATH": str(directory)}, capture_output=True, timeout=20)
    got = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", "tests/formats/sqlite-shell/SqliteDisplay.lean", *args],
        cwd=ROOT, capture_output=True, timeout=120)
    assert ref.returncode == got.returncode == 0, (ref.stderr, got.stderr, got.stdout)
    assert ref.stderr == got.stderr == b"", (ref.stderr, got.stderr)
    assert ref.stdout == got.stdout, (ref.stdout, got.stdout)
    print(f"SQLite 3.54.1 matched {len(ref.stdout)} stdout bytes and empty stderr.")


def check_machine(directory):
    # The batch protocol still rejects dot commands and reports the next frame.
    script = """BEGIN;
CREATE TABLE t(v ANY) STRICT;
INSERT INTO t VALUES (NULL), (''), ('λ,|"'), (-7), (1.0), (X'00FF');
COMMIT;
.mode csv;
SELECT * FROM t;
""".encode()
    path = directory / "test.db"
    for db in (":memory:", path):
        got = subprocess.run([SHELL, "session", db], cwd=directory, input=script,
                             capture_output=True, timeout=20)
        assert got.returncode == 1 and got.stderr == b"sqlite_lean: session completed with errors\n", got
        assert hashlib.sha256(got.stdout).hexdigest() == (
            "cd0697193453df3be19acb0b862f5ce140f7b81deff7c4358c71997ebbb18cae"), got.stdout
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        "283a800a6a223769ba402e94834d136df3c1d3395a5349884a8228d5663e0606")
    print("JSON stdout, stderr, exit status and committed database bytes unchanged.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_cli(Path(tmp))
        check_machine(Path(tmp))
