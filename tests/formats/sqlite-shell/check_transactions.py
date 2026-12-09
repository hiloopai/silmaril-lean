"""Compare the compiled :memory: transaction adapter to pinned SQLite 3.54.1."""
import ctypes as C
from pathlib import Path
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


def pinned_library(directory):
    # A standalone Python build may link its own SQLite statically. Use
    # the same checked shared object for statements and keyword enumeration.
    check.oracle(directory)
    lib = C.CDLL(str(check.CORPUS / "libsqlite3.so"))
    ptr, text, integer = C.c_void_p, C.c_char_p, C.c_int

    def bind(name, result, *args):
        fn = getattr(lib, "sqlite3_" + name)
        fn.restype = result
        fn.argtypes = args

    bind("libversion", text)
    bind("open", integer, text, C.POINTER(ptr))
    bind("close", integer, ptr)
    bind("prepare_v2", integer, ptr, text, integer, C.POINTER(ptr), C.POINTER(text))
    bind("step", integer, ptr)
    bind("finalize", integer, ptr)
    bind("errmsg", text, ptr)
    bind("changes", integer, ptr)
    bind("column_count", integer, ptr)
    bind("column_name", text, ptr, integer)
    bind("column_type", integer, ptr, integer)
    bind("column_int64", C.c_int64, ptr, integer)
    bind("column_text", text, ptr, integer)
    bind("keyword_count", integer)
    bind("keyword_name", integer, integer, C.POINTER(text), C.POINTER(integer))
    assert lib.sqlite3_libversion() == b"3.54.1"
    return lib


def oracle_frame(lib, db, sql):
    stmt, tail = C.c_void_p(), C.c_char_p()
    encoded = sql.encode()
    if lib.sqlite3_prepare_v2(db, encoded, -1, C.byref(stmt), C.byref(tail)):
        return "error", lib.sqlite3_errmsg(db).decode()
    try:
        assert stmt and not tail.value, sql
        columns = [lib.sqlite3_column_name(stmt, i).decode()
                   for i in range(lib.sqlite3_column_count(stmt))]
        rows = []
        while (status := lib.sqlite3_step(stmt)) == 100:  # SQLITE_ROW
            row = []
            for i in range(len(columns)):
                kind = lib.sqlite3_column_type(stmt, i)
                if kind == 1:  # SQLITE_INTEGER
                    row.append(lib.sqlite3_column_int64(stmt, i))
                elif kind == 3:  # SQLITE_TEXT (NUL-free in these fixtures)
                    row.append(lib.sqlite3_column_text(stmt, i).decode())
                else:
                    raise AssertionError((sql, kind))
            rows.append(row)
        if status != 101:  # SQLITE_DONE
            return "error", lib.sqlite3_errmsg(db).decode()
        if columns:
            return "rows", {"columns": columns, "rows": rows}
        if sql.startswith(("INSERT", "UPDATE", "DELETE")):
            return "changed", str(lib.sqlite3_changes(db))
        return "ok", "schema" if sql.startswith(("CREATE", "DROP")) else "transaction"
    finally:
        lib.sqlite3_finalize(stmt)


def oracle_results(lib, scripts):
    for script in scripts:
        db = C.c_void_p()
        status = lib.sqlite3_open(b":memory:", C.byref(db))
        try:
            assert status == 0
            results = []
            for sql in script:
                kind, detail = oracle_frame(lib, db, sql)
                results.append({"sql": sql, "kind": kind, "detail": detail})
        finally:
            status = lib.sqlite3_close(db)
            assert status == 0
        yield results


def keyword_cases(lib):
    # Enumerate the oracle's keywords independently of the Lean parser.
    word, size = C.c_char_p(), C.c_int()
    for index in range(lib.sqlite3_keyword_count()):
        status = lib.sqlite3_keyword_name(index, C.byref(word), C.byref(size))
        assert status == 0
        name = C.string_at(word, size.value).decode("ascii")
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
        lib = pinned_library(directory)
        expected = list(oracle_results(lib, SCRIPTS))
        keywords = list(oracle_results(lib, keyword_cases(lib)))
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
    main()
