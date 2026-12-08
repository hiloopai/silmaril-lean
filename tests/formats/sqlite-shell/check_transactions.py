"""Compare the compiled :memory: transaction adapter to pinned SQLite 3.54.1."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

# Reuse the hash check and the JSON, stderr, exit code and path assertions.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
from check_memory import session


CREATE = "CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT NOT NULL) STRICT;"
READ = "SELECT * FROM t ORDER BY id;"

SCRIPTS = [
    # All modes share the same single-connection behavior. Inner releases
    # preserve their writes, which can still be undone by the enclosing BEGIN.
    [CREATE, "BEGIN DEFERRED TRANSACTION;", "INSERT INTO t VALUES (1,'one');",
     "SAVEPOINT outer;", "SAVEPOINT inner;", "UPDATE t SET v='two' WHERE id=1;",
     "RELEASE SAVEPOINT outer;", READ, "ROLLBACK TRANSACTION;", READ,
     "BEGIN EXCLUSIVE;", "INSERT INTO t VALUES (2,'keep');", "END TRANSACTION;",
     "BEGIN IMMEDIATE TRANSACTION;", "DELETE FROM t WHERE id=1;", "COMMIT;", READ],

    # Lookup stops at the most recent case-insensitive match. ROLLBACK TO
    # retains the target and destroys newer marks. RELEASE reveals the older one.
    [CREATE, 'SAVEPOINT "S;""a";', "INSERT INTO t VALUES (1,'first');",
     """SAVEPOINT 's;"A';""", "INSERT INTO t VALUES (2,'second');", "SAVEPOINT child;",
     'ROLLBACK TRANSACTION TO SAVEPOINT [S;"A];', READ, "RELEASE child;",
     'ROLLBACK TO `s;"a`;', 'RELEASE "s;""a";', 'ROLLBACK TO "S;""a";', READ,
     "INSERT INTO t VALUES (3,'committed');", "SAVEPOINT child;",
     'RELEASE SAVEPOINT "S;""A";', "ROLLBACK;", READ, "RELEASE child;"],

    # DDL and rows across both tables move together. A duplicate after the
    # first tuple aborts just that statement, preserving earlier work and marks.
    [CREATE, "BEGIN;", "INSERT INTO t VALUES (1,'earlier');", "SAVEPOINT mark;",
     "CREATE TABLE aux(x INTEGER);", "INSERT INTO aux VALUES (42);",
     "INSERT INTO t VALUES (2,'tentative'),(1,'duplicate');", READ, "SELECT * FROM aux;",
     "UPDATE t SET v=NULL WHERE id=1;", "INSERT INTO t VALUES (2,'retry');", READ,
     "DROP TABLE t;", "CREATE TABLE t(replaced TEXT);", "ROLLBACK TO mark;",
     "SELECT * FROM aux;", READ, "CREATE TABLE aux(fresh TEXT);", "RELEASE mark;",
     "ROLLBACK;", "SELECT * FROM aux;", READ],

    # Full COMMIT and ROLLBACK also close transactions opened by SAVEPOINT.
    ["COMMIT;", "ROLLBACK;", "SAVEPOINT a;", "BEGIN;", CREATE, "SAVEPOINT b;",
     "COMMIT TRANSACTION;", "RELEASE a;", "ROLLBACK TO b;", "SAVEPOINT a;",
     "DROP TABLE t;", "ROLLBACK;", READ, "BEGIN;", "BEGIN;", "END;"],

    # Quoting, comments, ASCII-only folding and the optional final semicolon.
    ["bEgIn/* ; */iMmEdIaTe;", "SAVEPOINT '';", 'RELEASE "";',
     "SAVEPOINT 'a''b';", 'RELEASE "a\'b";', "SAVEPOINT `a``b`;", "RELEASE [a`b];",
     'SAVEPOINT "Ä";', 'ROLLBACK TO "ä";', 'RELEASE "Ä";',
     "SAVEPOINT end;", 'ROLLBACK TO "END";', "RELEASE end;", "cOmMiT"],

    # An unfinished session yields no extra control result. The next process is fresh.
    [CREATE, "BEGIN;", "SAVEPOINT a;", "INSERT INTO t VALUES (1,'pending');", READ[:-1]],
    [READ, "RELEASE a;", "COMMIT;"],
]


def oracle_results(scripts):
    import sqlite3

    assert sqlite3.sqlite_version == "3.54.1"
    for script in scripts:
        db = sqlite3.connect(":memory:", isolation_level=None)
        results = []
        for sql in script:
            try:
                cursor = db.execute(sql)
                if cursor.description is not None:
                    kind, detail = "rows", {"columns": [c[0] for c in cursor.description],
                                            "rows": cursor.fetchall()}
                elif cursor.rowcount >= 0:
                    kind, detail = "changed", str(cursor.rowcount)
                else:
                    kind = "ok"
                    detail = "schema" if sql.startswith(("CREATE", "DROP")) else "transaction"
            except sqlite3.Error as error:
                kind, detail = "error", str(error)
            results.append({"sql": sql, "kind": kind, "detail": detail})
        db.close()
        yield results


def keyword_cases():
    # Enumerate the oracle's keywords independently of the Lean parser.
    import ctypes

    lib = ctypes.CDLL("libsqlite3.so.0")
    word, size = ctypes.c_char_p(), ctypes.c_int()
    for index in range(lib.sqlite3_keyword_count()):
        assert lib.sqlite3_keyword_name(index, ctypes.byref(word), ctypes.byref(size)) == 0
        name = ctypes.string_at(word, size.value).decode("ascii")
        yield [f"SAVEPOINT {name};", f"ROLLBACK TO SAVEPOINT {name};", f"RELEASE SAVEPOINT {name};"]


def check_keywords(directory, cases):
    commands, kinds = [], []
    for case in cases:
        for result in case:
            commands.append(result["sql"])
            kinds.append(result["kind"])
        # Ordinary identifiers retain the original shell policy even for
        # keywords accepted as bare savepoint names.
        name = case[0]["sql"].split()[1].rstrip(";")
        commands.extend([f"CREATE TABLE {name}(v INTEGER);", f"CREATE TABLE t({name} INTEGER);"])
        kinds.extend(["error", "error"])
    session(directory, "\n".join(commands), " ".join(kinds))


def check_rejections(directory):
    # Incomplete or malformed controls cannot execute a valid prefix.
    lines = session(directory, "BEGIN IMMEDIATE EXCLUSIVE; COMMIT; BEGIN; SAVEPOINT a;"
                    "CREATE TABLE alive(x INTEGER);"
                    "ROLLBACK TO; RELEASE SAVEPOINT; COMMIT junk; END junk;"
                    "ROLLBACK TO a junk; RELEASE a junk; SAVEPOINT select;"
                    "CREATE TABLE end(x INTEGER); SELECT * FROM alive; RELEASE a; END;",
                    "error error ok ok ok error error error error error error error error rows ok ok")
    assert lines[1]["detail"] == "cannot commit - no transaction is active"
    assert all(line["detail"] for line in lines)
    session(directory, "BEGIN; SAVEPOINT 'unterminated; COMMIT;", "ok error")
    session(directory, "BEGIN; CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1;"
            "COMMIT; END;", "ok error")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        check.oracle(directory)
        # Load the pinned shared library only in the oracle process. The
        # sqlite_lean process runs with its ordinary environment.
        oracle = subprocess.run(
            [sys.executable, "-I", __file__, "--oracle"],
            env=os.environ | {"LD_LIBRARY_PATH": tmp}, check=True,
            text=True, capture_output=True, timeout=20)
        expected, keywords = json.loads(oracle.stdout)
        assert len(expected) == len(SCRIPTS)
        for script, results in zip(SCRIPTS, expected):
            kinds = " ".join(r["kind"] for r in results)
            actual = session(directory, "\n".join(script), kinds)
            assert actual == results, (actual, results)
        check_rejections(directory)
        check_keywords(directory, keywords)
    print(f"SQLite 3.54.1 matched {sum(map(len, SCRIPTS))} transaction frames. "
          f"All {len(keywords)} keywords, malformed controls, trigger stop and process status passed.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--oracle"]:
        print(json.dumps([list(oracle_results(SCRIPTS)), list(oracle_results(keyword_cases()))]))
    else:
        main()
