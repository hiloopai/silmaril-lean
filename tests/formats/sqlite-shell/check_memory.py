"""Process contract for the native, single-database :memory: session."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / "corpus/elf/sqlite/x86_64"
SHELL = ROOT / ".lake/build/bin/sqlite_lean"


def successful(result):
    assert result.returncode == 0 and not result.stderr, result
    return result.stdout


def oracle(directory):
    for line in (CORPUS / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split()
        assert hashlib.sha256((CORPUS / name).read_bytes()).hexdigest() == expected
    (directory / "libsqlite3.so.0").symlink_to(CORPUS / "libsqlite3.so")
    env = os.environ | {"LD_LIBRARY_PATH": str(directory)}
    version = successful(subprocess.run([CORPUS / "sqlite3", "--version"], env=env,
                                        text=True, capture_output=True, timeout=20))
    assert version.startswith("3.54.1 "), version
    return lambda *args, stdin=None: subprocess.run([CORPUS / "sqlite3", "-init", "/dev/null", *args],
                                                    env=env, input=stdin, text=True,
                                                    capture_output=True, timeout=20)


def run(directory, *args, script=b""):
    return subprocess.run([SHELL, "session", *args], cwd=directory, input=script,
                          capture_output=True, timeout=20)


def session(directory, script, kinds):
    result = run(directory, ":memory:", script=script.encode())
    failed = "error" in kinds
    assert result.returncode == int(failed), result
    assert result.stderr == (b"sqlite_lean: session completed with errors\n" if failed else b""), result
    lines = [json.loads(line) for line in result.stdout.splitlines()]
    assert [line["kind"] for line in lines] == kinds.split(), lines
    assert all(set(line) == {"kind", "detail", "sql"} for line in lines)
    assert not (directory / ":memory:").exists()
    return lines


def check_tables(directory):
    script = """-- ignored ; ' "
    CREATE TABLE "Books;""A" (Id INTEGER PRIMARY KEY, Body TEXT NOT NULL, r REAL, b BLOB) STRICT;
    CREATE TABLE notes (v ANY) STRICT; INSERT INTO notes VALUES ('007'), (1.0);
    INSERT INTO "books;""a" (body, b, r)
      VALUES ('It''s; λ /* */', X'00ff80', -0.000000123456789), ('', x'', 1);
    SELECT rowid, b, R, body FROM "Books;""A" ORDER BY Id DESC;
    UPDATE "Books;""A" SET Body = 'new' WHERE rowid = 1;
    DELETE FROM "Books;""A" WHERE id = 2;
    SELECT * FROM "Books;""A" WHERE id=1;
    DROP TABLE "Books;""A"; /* ; */ CREATE TABLE "Books;""A" (fresh INTEGER);
    SELECT * FROM "Books;""A"; SELECT rowid, v FROM Notes"""
    lines = session(directory, script,
                    "ok ok changed changed rows changed changed rows ok ok rows rows")
    assert lines[3]["sql"] == script[script.index('INSERT INTO "books'):script.index("    SELECT")].strip()
    d = [line["detail"] for line in lines]
    assert d[:4] == ["schema", "schema", "2", "2"]
    assert d[4] == {"columns": ["Id", "b", "r", "Body"], "rows": [
        [2, {"blob": ""}, 1.0, ""], [1, {"blob": "00FF80"}, -0.000000123456789, "It's; λ /* */"]]}
    assert type(d[4]["rows"][0][2]) is float
    assert d[5:7] == ["1", "1"]
    assert d[7]["rows"] == [[1, "new", -0.000000123456789, {"blob": "00FF80"}]]
    assert d[10] == {"columns": ["fresh"], "rows": []}
    assert d[11] == {"columns": ["rowid", "v"], "rows": [[1, "007"], [2, 1.0]]}
    assert type(d[11]["rows"][1][1]) is float
    session(directory, "SELECT * FROM notes;", "error")  # Fresh connection.


def check_atomicity(directory):
    script = """
    CREATE TABLE a(n INTEGER NOT NULL, pk INTEGER PRIMARY KEY);
    INSERT INTO a VALUES (-9223372036854775808, 9);
    INSERT INTO a VALUES (2, NULL), (3, 9);
    UPDATE a SET n = NULL WHERE pk = 9;
    UPDATE a SET n = NULL WHERE pk = 404;
    DELETE FROM a WHERE pk = 404;
    INSERT INTO a (n) VALUES (9223372036854775807);
    SELECT * FROM a;"""
    lines = session(directory, script, "ok changed error error changed changed changed rows")
    assert lines[2]["detail"] == "UNIQUE constraint failed: a.pk"
    assert lines[3]["detail"] == "NOT NULL constraint failed: a.n"
    assert [line["detail"] for line in lines[4:7]] == ["0", "0", "1"]
    assert lines[7]["detail"]["rows"] == [[-(2**63), 9], [2**63 - 1, 10]]


def json_values(text):
    decoder = json.JSONDecoder()
    values = []
    index = 0
    while index < len(text):
        while index < len(text) and text[index].isspace():
            index += 1
        if index == len(text):
            break
        value, index = decoder.raw_decode(text, index)
        values.append(value)
    return values


def check_non_strict_affinity(directory):
    script = """
    CREATE TABLE ns(a ANY, b, c VARCHAR, d DOUBLE, e BLOBBY, f NUMERIC, id INTEGER PRIMARY KEY);
    INSERT INTO ns(a,b,c,d,e,f,id) VALUES
      ('0007', X'00ff', 8, '3', '5', '6', NULL),
      (NULL, X'', X'ab', NULL, NULL, NULL, NULL);
    SELECT id,a,b,c,d,e,f FROM ns ORDER BY id;
    UPDATE ns SET c=10 WHERE rowid=1;
    UPDATE ns SET d=2 WHERE id=1;
    SELECT rowid,c,d FROM ns ORDER BY rowid;
    CREATE TABLE st(v ANY) STRICT;
    CREATE TABLE ord(v ANY);
    INSERT INTO st VALUES('0007');
    INSERT INTO ord VALUES('0007');
    SELECT rowid,v FROM st;
    SELECT rowid,v FROM ord;"""
    lines = session(directory, script,
                    "ok changed rows changed changed rows ok ok changed changed rows rows")
    d = [line["detail"] for line in lines]
    assert d[2] == {"columns": ["id", "a", "b", "c", "d", "e", "f"], "rows": [
        [1, 7, {"blob": "00FF"}, "8", 3.0, "5", 6],
        [2, None, {"blob": ""}, {"blob": "AB"}, None, None, None],
    ]}
    assert type(d[2]["rows"][0][4]) is float
    assert d[3:5] == ["1", "1"]
    assert d[5] == {"columns": ["id", "c", "d"], "rows": [[1, "10", 2.0], [2, {"blob": "AB"}, None]]}
    assert d[10] == {"columns": ["rowid", "v"], "rows": [[1, "0007"]]}
    assert d[11] == {"columns": ["rowid", "v"], "rows": [[1, 7]]}

    with tempfile.TemporaryDirectory() as native_temp:
        native = oracle(Path(native_temp))
        native_script = """
    CREATE TABLE ns(a ANY, b, c VARCHAR, d DOUBLE, e BLOBBY, f NUMERIC, id INTEGER PRIMARY KEY);
    INSERT INTO ns(a,b,c,d,e,f,id) VALUES
      ('0007', X'00ff', 8, '3', '5', '6', NULL),
      (NULL, X'', X'ab', NULL, NULL, NULL, NULL);
    SELECT id,a,hex(b) AS b_hex,typeof(c) AS c_type,hex(c) AS c_hex,d,e,f FROM ns ORDER BY id;
    UPDATE ns SET c=10 WHERE rowid=1; SELECT changes() AS changed;
    UPDATE ns SET d=2 WHERE id=1; SELECT changes() AS changed;
    SELECT rowid,typeof(c) AS c_type,hex(c) AS c_hex,d FROM ns ORDER BY rowid;
    CREATE TABLE st(v ANY) STRICT;
    CREATE TABLE ord(v ANY);
    INSERT INTO st VALUES('0007');
    INSERT INTO ord VALUES('0007');
    SELECT rowid,v FROM st;
    SELECT rowid,v FROM ord;"""
        native_results = json_values(successful(native("-json", ":memory:", native_script)))
    assert native_results == [
        [
            {"id": 1, "a": 7, "b_hex": "00FF", "c_type": "text", "c_hex": "38", "d": 3.0, "e": "5", "f": 6},
            {"id": 2, "a": None, "b_hex": "", "c_type": "blob", "c_hex": "AB", "d": None, "e": None, "f": None},
        ],
        [{"changed": 1}], [{"changed": 1}],
        [
            {"id": 1, "c_type": "text", "c_hex": "3130", "d": 2.0},
            {"id": 2, "c_type": "blob", "c_hex": "AB", "d": None},
        ],
        [{"rowid": 1, "v": "0007"}],
        [{"rowid": 1, "v": 7}],
    ]

    alias = session(directory, """
    CREATE TABLE r(id INTEGER PRIMARY KEY, v);
    INSERT INTO r(id,v) VALUES('0003', 'x');
    SELECT rowid,id,v FROM r;""", "ok changed rows")
    assert alias[-1]["detail"] == {"columns": ["id", "id", "v"], "rows": [[3, 3, "x"]]}

    unsupported = session(directory, """
    CREATE TABLE ns(f NUMERIC, id INTEGER PRIMARY KEY);
    INSERT INTO ns VALUES (1, NULL);
    UPDATE ns SET f='5.5' WHERE id=1;
    CREATE TABLE bad(id INT PRIMARY KEY);
    SELECT * FROM ns;""", "ok changed error error rows")
    assert "numericTextRealSyntax" in unsupported[2]["detail"]
    assert unsupported[3]["detail"] == "only INTEGER PRIMARY KEY is supported"
    assert unsupported[-1]["detail"]["rows"] == [[1, 1]]


def check_insert_priority(directory):
    for suffix in ("", " STRICT"):
        lines = session(directory, f"""
        CREATE TABLE t(i INTEGER PRIMARY KEY, v TEXT NOT NULL){suffix};
        INSERT INTO t VALUES (1, 'keep');
        INSERT INTO t VALUES (2, 'undo'), (1, NULL);
        INSERT INTO t VALUES (1, 'duplicate'), (2, NULL);
        INSERT INTO t VALUES (2, NULL), (1, 'duplicate');
        SELECT * FROM t ORDER BY i;""", "ok changed error error error rows")
        assert [line["detail"] for line in lines[2:5]] == [
            "NOT NULL constraint failed: t.v",
            "UNIQUE constraint failed: t.i",
            "NOT NULL constraint failed: t.v",
        ], lines
        assert lines[-1]["detail"]["rows"] == [[1, "keep"]]

    # A NULL alias allocates a key. Invalid keys precede NOT NULL, which
    # follows declaration order even with reordered or omitted columns.
    lines = session(directory, """
    CREATE TABLE t(b BLOB, v TEXT NOT NULL, i INTEGER PRIMARY KEY NOT NULL, w TEXT NOT NULL) STRICT;
    INSERT INTO t VALUES (NULL, 'keep', NULL, 'w');
    INSERT INTO t(w, i, b) VALUES (NULL, 1, 4);
    INSERT INTO t VALUES (4, NULL, 'bad', NULL);
    INSERT INTO t VALUES (4, 'v', 1, 'w');
    INSERT INTO t VALUES (4, 'v', 2, 'w');
    SELECT * FROM t;""", "ok changed error error error error rows")
    assert [line["detail"] for line in lines[2:6]] == [
        "NOT NULL constraint failed: t.v",
        "expected integer primary key",
        "UNIQUE constraint failed: t.i",
        "expected BLOB: b",
    ], lines
    assert lines[-1]["detail"]["rows"] == [[None, "keep", 1, "w"]]


def check_keyword_boundaries(directory):
    lines = session(directory, """
    CREATE TABLE selectx(isnullx INTEGER, mixed INTEGER) STRICT;
    INSERT INTO selectx VALUES (1, 2);
    SELECT isnullx, mixed FROM selectx;
    CREATE TABLE "select" ("is" INTEGER, "isnull" INTEGER) STRICT;
    INSERT INTO "select" ("is", "isnull") VALUES (3, 4);
    SELECT "is", "isnull" FROM "select";""",
                    "ok changed rows ok changed rows")
    assert lines[2]["detail"] == {"columns": ["isnullx", "mixed"], "rows": [[1, 2]]}
    assert lines[5]["detail"] == {"columns": ["is", "isnull"], "rows": [[3, 4]]}

    for script, keyword in [
        ("CREATE TABLE t(is INTEGER) STRICT;", "is"),
        ("CREATE TABLE t(isnull INTEGER) STRICT;", "isnull"),
        ("CREATE TABLE t(SeLeCt INTEGER) STRICT;", "SeLeCt"),
    ]:
        lines = session(directory, script, "error")
        assert f"quote keyword used as a name: {keyword}" in lines[0]["detail"], lines


def check_refusals(directory):
    bad = [
        "CREATE TABLE t(x TEXT)", "CREATE TABLE u(x TEXT, X INTEGER)",
        "CREATE TABLE u(v TEXT PRIMARY KEY)", "CREATE TABLE u(rowid INTEGER)",
        "INSERT INTO t VALUES (1)", "INSERT INTO t VALUES (1, 2)",
        "INSERT INTO t VALUES (1, X'0')", "INSERT INTO t VALUES (1, X'gg')",
        "INSERT INTO t VALUES (9223372036854775808, NULL)",
        "INSERT INTO t VALUES (1, NULL) trailing", "INSERT INTO t(x, x) VALUES (1, 2)",
        "SELECT missing FROM t", "UPDATE t SET x=3 WHERE x=1", "DELETE FROM t",
        "BEGIN IMMEDIATE EXCLUSIVE", "ATTACH 'file.db' AS other", "PRAGMA journal_mode=WAL",
    ]
    lines = session(directory, "CREATE TABLE t(x INTEGER, b BLOB) STRICT;" +
                    ";".join(bad) + "; INSERT INTO t VALUES (1, NULL); SELECT * FROM t",
                    "ok " + "error " * len(bad) + "changed rows")
    assert lines[-1]["detail"] == {"columns": ["x", "b"], "rows": [[1, None]]}
    session(directory, "INSERT INTO t VALUES ('unfinished; SELECT * FROM t;", "error")
    session(directory, "CREATE TEMP TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; "
            "CREATE TABLE u(x TEXT); END;", "error")
    session(directory, "; /* ; */; -- nothing", "")
    assert not (directory / "file.db").exists()


def check_framing(directory):
    lines = session(directory, "\ufeffBEGIN; CREATE TABLE t(v TEXT); ROLLBACK;"
                    "CREATE TABLE t(v TEXT); INSERT INTO t VALUES ('\ufeff;λ'); SELECT * FROM t;",
                    "ok ok ok ok changed rows")
    assert lines[0]["sql"] == "BEGIN;" and lines[-1]["detail"]["rows"] == [["\ufeff;λ"]]
    lines = session(directory, "\ufeff/* ; */ EXPLAIN QUERY PLAN CREATE TEMPORARY TRIGGER tr "
                    "AFTER INSERT ON t BEGIN SELECT 1; DELETE FROM t WHERE rowid=1; END;", "error")
    assert lines[0]["detail"] == "triggers are unsupported, batch stopped"
    session(directory, "\ufeff", "")


def check_entry(directory):
    assert b":memory:" in run(directory, "--help").stdout
    assert run(directory).returncode == 2
    for script in (b"\xff", b"CREATE TABLE t(v TEXT);\x00",
                   ("\ufeff\ufeffBEGIN; CREATE TABLE t(v TEXT);").encode(),
                   ("CREATE TABLE t(v TEXT); \ufeffBEGIN;").encode()):
        result = run(directory, ":memory:", script=script)
        assert result.returncode == 1 and not result.stdout and result.stderr, result
    old = directory / "existing.sqlite"
    old.write_bytes(b"untouched")
    for path in (old.name, "./:memory:", "file::memory:"):
        result = run(directory, path, script=b"CREATE TABLE t(v INTEGER);")
        assert result.returncode == 1 and result.stderr, result
        assert not result.stdout
    assert old.read_bytes() == b"untouched"
    assert list(directory.iterdir()) == [old]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        check_tables(directory)
        check_non_strict_affinity(directory)
        check_atomicity(directory)
        check_insert_priority(directory)
        check_keyword_boundaries(directory)
        check_refusals(directory)
        check_framing(directory)
        check_entry(directory)
    print("Native in-memory catalog, typed CRUD, atomic errors and file refusals passed.")
