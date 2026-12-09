"""Native packed-file sessions on Linux x86-64. --trace adds syscall fault injection."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import SHELL, SCHEMA, oracle, run, successful
from check_memory import session as memory_session

CREATE = "CREATE TABLE t(x ANY) STRICT;"
READ = "SELECT * FROM t;"
ADD = "INSERT INTO t VALUES (1);"


def stamp(path):
    m = path.stat()
    return m.st_ino, m.st_mtime_ns, hashlib.sha256(path.read_bytes()).digest()


def header(path):
    data = path.read_bytes()
    counter, cookie, validity = (int.from_bytes(data[i:i+4], "big") for i in (24, 40, 92))
    assert counter == validity
    return counter, cookie


def stage(path):
    return path.with_name(path.name + ".sqlite-lean-stage")


def responses(result, kinds):
    failed = "error" in kinds
    assert result.returncode == int(failed), result
    assert result.stderr == ("sqlite_lean: session completed with errors\n" if failed else ""), result
    lines = [json.loads(line) for line in result.stdout.splitlines()]
    assert [line["kind"] for line in lines] == kinds.split(), lines
    return [line["detail"] for line in lines]


def session(path, script, kinds, prefix=()):
    result = subprocess.run([*prefix, SHELL, "session", path], input=script, text=True,
                            capture_output=True, timeout=20)
    return responses(result, kinds)


def refuse(path, reason=""):
    result = subprocess.run([SHELL, "session", path], input=CREATE, text=True,
                            capture_output=True, timeout=5)
    assert result.returncode == 1 and not result.stdout and result.stderr, result
    assert reason in result.stderr, result


def verify(sql, path, query, expected):
    before = stamp(path)
    assert successful(sql("-readonly", path, "PRAGMA integrity_check;" + query)) == "ok\n" + expected
    assert stamp(path) == before


def check_crud(sql, path):
    session(path, """
        BEGIN IMMEDIATE;
        CREATE TABLE a(id INTEGER PRIMARY KEY, v TEXT NOT NULL, n REAL) STRICT;
        CREATE TABLE b(payload BLOB, v ANY) STRICT;
        INSERT INTO a VALUES (-7,'λ',2),(1,'draft',1.25);
        INSERT INTO b VALUES (X'0080','000123'),(NULL,7.0);
        SAVEPOINT m; DROP TABLE a; CREATE TABLE lost(x INTEGER) STRICT;
        ROLLBACK TO m; RELEASE m; COMMIT;
        BEGIN; DELETE FROM a WHERE id=-7;
    """, "ok ok ok changed changed ok ok ok ok ok ok ok changed")
    assert header(path) == (1, 2)
    assert path.stat().st_mode & 0o777 == 0o600
    before = stamp(path)
    rows = session(path, """
        SELECT * FROM a ORDER BY id DESC; SELECT rowid,payload,v FROM b;
        BEGIN; UPDATE a SET v='discard' WHERE id=-7; ROLLBACK;
        SAVEPOINT s; DELETE FROM a WHERE id=-7; ROLLBACK TO s; RELEASE s;
        UPDATE a SET n=3 WHERE id=2; DELETE FROM b WHERE rowid=3;
    """, "rows rows ok changed ok ok changed ok ok changed changed")
    assert rows[0] == {"columns": ["id", "v", "n"], "rows": [[1, "draft", 1.25], [-7, "λ", 2.0]]}
    assert rows[1]["rows"] == [[1, {"blob": "0080"}, "000123"], [2, None, 7.0]]
    assert type(rows[1]["rows"][1][2]) is float
    assert rows[-2:] == ["0", "0"] and stamp(path) == before
    session(path, """
        SAVEPOINT outermost; UPDATE a SET v='final' WHERE id=-7;
        SAVEPOINT inner1; DELETE FROM a WHERE id=1; RELEASE outermost;
        INSERT INTO b VALUES (X'FF',NULL);
    """, "ok changed ok changed ok changed")
    assert header(path) == (3, 2)
    assert session(path, "SELECT * FROM a;", "rows")[0]["rows"] == [[-7, "final", 2.0]]
    verify(sql, path, """
        PRAGMA page_size; PRAGMA page_count;
        SELECT rowid,id,v,n,typeof(n) FROM a;
        SELECT rowid,hex(payload),typeof(payload),v,typeof(v) FROM b ORDER BY rowid;
    """, "512\n3\n-7|-7|final|2.0|real\n1|0080|blob|000123|text\n2||null|7.0|real\n3|FF|blob||null\n")


def check_import(sql, path):
    original = 'CREATE TABLE "ints"("v" INT NOT NULL) STRICT'
    successful(sql(path, f"PRAGMA page_size=512; {SCHEMA}; {original};"
                   "INSERT INTO ints(rowid,v) VALUES(-99,4);"
                   "PRAGMA user_version=33; PRAGMA application_id=12345;"))
    counter, cookie = header(path)
    version = path.read_bytes()[96:100]
    before = stamp(path)
    session(path, "", "")
    session(path, "BEGIN; SELECT * FROM ints; END;", "ok rows ok")
    assert stamp(path) == before
    session(path, "BEGIN; DROP TABLE ints; CREATE TABLE ints(x ANY) STRICT; ROLLBACK;"
            "UPDATE ints SET v=5 WHERE rowid=-99;", "ok ok ok ok changed")
    assert header(path) == (counter + 1, cookie)
    verify(sql, path, "SELECT sql FROM sqlite_schema ORDER BY rowid; SELECT rowid,v FROM ints;",
           SCHEMA + "\n" + original + "\n-99|5\n")
    session(path, "BEGIN; DROP TABLE sample; CREATE TABLE sample(v TEXT) STRICT;"
            "INSERT INTO sample VALUES('new'); COMMIT;", "ok ok ok changed ok")
    assert header(path) == (counter + 2, cookie + 2)
    assert path.read_bytes()[96:100] == version
    verify(sql, path, "PRAGMA user_version; PRAGMA application_id;"
           "SELECT rowid,rootpage,sql FROM sqlite_schema ORDER BY rowid; SELECT * FROM sample;",
           '33\n12345\n1|2|' + original + '\n2|3|CREATE TABLE "sample"("v" TEXT) STRICT\nnew\n')
    # Reusing the table name must not restore the dropped INT declaration.
    session(path, "DROP TABLE ints; CREATE TABLE ints(v INTEGER NOT NULL) STRICT;", "ok ok")
    verify(sql, path, "SELECT sql FROM sqlite_schema WHERE name='ints';",
           'CREATE TABLE "ints"("v" INTEGER NOT NULL) STRICT\n')


def check_sample(sql, path):
    assert successful(run(SHELL, "create", path, "1", "2")) == ""
    session(path, "UPDATE sample SET amount=-7 WHERE id=1;", "changed")
    before = stamp(path)
    assert session(path, "INSERT INTO sample VALUES(2,4),(1,NULL);", "error") == [
        "NOT NULL constraint failed: sample.amount"]
    select = "SELECT * FROM sample LIMIT 1;"
    session(path, select, "error")  # No fallback to the fixed SELECT parser.
    assert json.loads(successful(run(SHELL, "query", path, select)))["rows"] == [[1, -7]]
    assert successful(run(SHELL, "schema", path)) == SCHEMA + ";\n"
    assert stamp(path) == before
    verify(sql, path, select, "1|-7\n")


def check_framing(sql, path):
    session(path, "\ufeffBEGIN;" + CREATE + ADD + "ROLLBACK;", "ok ok changed ok")
    assert not path.exists()
    session(path, CREATE, "ok")
    before = stamp(path)
    rollback = "\ufeffBEGIN;" + ADD + READ + "ROLLBACK;" + READ
    rows = session(path, rollback, "ok changed rows ok rows")
    assert rows[2]["rows"] == [[1]] and rows[-1]["rows"] == []
    # The pinned shell sees the same pending row and rolls it back.
    assert successful(sql(path, rollback)) == "1\n"
    assert stamp(path) == before

    trigger = "TRIGGER tr AFTER INSERT ON t BEGIN SELECT ';';" + ADD + "END;" + ADD
    for prefix in ("\ufeffCREATE ", "\ufeff-- ;\nEXPLAIN CREATE TEMP/**/",
                   "\ufeff/* ; */ eXpLaIn QUERY PLAN cReAtE\fTEMPORARY "):
        assert session(path, prefix + trigger, "error") == ["triggers are unsupported, batch stopped"]
    assert stamp(path) == before

    # Ambiguous layout or token boundaries anywhere refuse the entire batch.
    # Even a complete edit preceding the bad bytes must never run.
    new = path.with_name("absent")
    for target, edit in ((path, ADD), (new, CREATE)):
        for raw in (b"\xef", b"\xef\xbb", b"\xef\xbb\xff", b"\xef\xbb\xbf" * 2,
                    b"\x00", b" \xef\xbb\xbfBEGIN;", b"CREATE \x0bTRIGGER tr",
                    b"CREATE \xef\xbb\xbfTEMP TRIGGER tr", b"SELECT $p(a;END;);",
                    b"CREATE VIRTUAL TABLE v USING m(arg;END;);", b"COMMIT/*"):
            result = subprocess.run([SHELL, "session", target], input=edit.encode() + raw,
                                    capture_output=True, timeout=5)
            assert result.returncode == 1 and result.stderr and not result.stdout, result
            assert not new.exists() and not stage(target).exists() and stamp(path) == before
    # A misplaced mark after valid DDL wins over an invalid path, before open.
    result = run(SHELL, "session", new / "child", stdin=CREATE + "\ufeffBEGIN;")
    assert result.returncode == 1 and "unexpected BOM" in result.stderr and not result.stdout

    # Quoted data and comments cannot turn into trigger headers. A real
    # trigger stop drops the open transaction but keeps earlier commits.
    value = "\ufeff; CREATE TRIGGER"
    details = session(path, "\ufeff/* \ufeff */ INSERT INTO t VALUES('" + value +
                      "'); BEGIN;" + ADD + "CREATE " + trigger, "changed ok changed error")
    assert details[-1] == "triggers are unsupported, batch stopped"
    assert session(path, READ, "rows")[0]["rows"] == [[value]]
    verify(sql, path, "SELECT hex(x) FROM t;", value.encode().hex().upper() + "\n")


def check_opener_stop(sql, path):
    labeled = "BEGIN TRANSACTION mylabel;"
    # SQLite accepts the label and rolls back. Our grammar refuses it.
    assert successful(sql(":memory:", CREATE + labeled + ADD + "ROLLBACK;" + READ)) == ""
    session(path, labeled + CREATE + ADD + "ROLLBACK;", "error")
    assert not path.exists() and not stage(path).exists()

    session(path, CREATE + ADD, "ok changed")
    before = stamp(path)
    for opener in (labeled, '\ufeff/* ; */ bEgIn/**/EXCLUSIVE TRANSACTION "label;1";',
                   "BEGIN IMMEDIATE EXCLUSIVE;", "SAVEPOINT;", "SAVEPOINT select;",
                   "-- ignored\nsAvEpOiNt/* ; */'two;words' extra;"):
        memory = memory_session(path.parent, opener + CREATE, "error ok")
        errors = session(path, opener + ADD + "ROLLBACK;" + READ, "error")
        assert errors == [memory[0]["detail"]] and stamp(path) == before
    verify(sql, path, READ, "1\n")

    # Prior explicit commit survives. Neither the pending DELETE nor the
    # COMMIT and INSERT after the malformed nested opener may reach disk.
    session(path, "BEGIN;" + ADD + "COMMIT; SAVEPOINT live; DELETE FROM t WHERE rowid=1;"
            'SAVEPOINT "bad;mark" extra; COMMIT;' + ADD, "ok changed ok ok changed error")
    assert header(path) == (3, 1)
    verify(sql, path, READ, "1\n1\n")

    # Only an exact unquoted opener token with a parse error stops the batch.
    # A nested BEGIN parses successfully and remains a recoverable state error.
    details = session(path, 'BEGINNER; SAVEPOINT_1; "BEGIN"; /* SAVEPOINT */ SELECT 1;'
                      'BEGIN; BEGIN; SAVEPOINT "select";' + ADD + 'RELEASE "select"; COMMIT;',
                      "error error error error ok error ok changed ok ok")
    assert details[5] == "cannot start a transaction within a transaction"
    verify(sql, path, READ, "1\n1\n1\n")


def check_limits(sql, path):
    session(path, "", "")
    # Ordinary affinity and new INT declarations are memory-only. Imported
    # INT still round-trips through the packed catalog in check_import.
    declarations = "CREATE TABLE ints(x INT) STRICT; CREATE TABLE ordinary(x ANY,y);"
    memory_session(path.parent, declarations, "ok ok")
    session(path, declarations, "error error")
    session(path, "BEGIN; END; SELECT * FROM sample; CREATE TABLE t(x INTEGER);"
            "BEGIN;" + CREATE + ADD, "ok ok error error ok ok changed")
    assert not path.exists()
    session(path, CREATE, "ok")
    before = stamp(path)
    too_big = "INSERT INTO t VALUES(2),('" + "x" * 478 + "');"
    page_full = "INSERT INTO t VALUES " + ",".join(["(0)"] * 85) + ";"
    big_schema = 'CREATE TABLE "' + "a" * 140 + '"(v ANY) STRICT;'
    results = session(path, too_big + page_full + big_schema + READ, "error error error rows")
    assert all("capacity" in msg for msg in results[:3])
    assert results[-1]["rows"] == [] and stamp(path) == before
    session(path, "BEGIN;" + ADD + "CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1;"
            "COMMIT; END;", "ok changed error")
    assert stamp(path) == before
    results = session(path, "BEGIN;" + ADD + "SAVEPOINT m;" + too_big + READ +
                      "RELEASE m; COMMIT;", "ok changed ok error rows ok ok")
    assert results[4]["rows"] == [[1]] and header(path) == (2, 1)
    verify(sql, path, READ, "1\n")
    session(path, "DROP TABLE t;", "ok")
    assert path.stat().st_size == 512
    verify(sql, path, "SELECT count(*) FROM sqlite_schema;", "0\n")
    session(path, CREATE, "ok")


def check_admission(sql, directory):
    path = directory / "admission"
    session(path, CREATE, "ok")
    before = stamp(path)
    for suffix in ("-wal", "-shm", "-journal"):
        side = Path(str(path) + suffix)
        side.symlink_to("missing")
        refuse(path, "sidecar")
        assert side.is_symlink()
        side.unlink()
    other = directory / "other"
    side = directory / "other-wal"
    side.write_bytes(b"journal")
    refuse(other, "sidecar")
    refuse(side, "unsafe")
    assert not other.exists() and side.read_bytes() == b"journal"
    side.unlink()
    for target in (path, other, directory):
        alias = directory / "alias"
        alias.symlink_to(target)
        refuse(alias / path.name if target == directory else alias)
        assert alias.is_symlink()
        alias.unlink()
    os.link(path, other)
    refuse(path, "one link")
    refuse(other, "one link")
    other.unlink()
    os.mkfifo(other)
    refuse(other, "regular")
    other.unlink()
    refuse(directory, "regular")
    refuse(directory / ".." / directory.name / path.name, "unsafe")
    refuse(directory / "missing" / "db")
    assert stamp(path) == before
    data = path.read_bytes()
    for raw in (b"", data[:-1], data + bytes(512), bytes(512 * 69),
                data[:18] + b"\x02\x02" + data[20:], data[:512] + b"\x05" + data[513:]):
        other.write_bytes(raw)
        before = stamp(other)
        refuse(other)
        assert stamp(other) == before
    other.unlink()
    for ddl in ('CREATE TABLE "t"("v" INTEGER);', 'CREATE TABLE unquoted(v ANY) STRICT;',
                'CREATE TABLE "t"("v" TEXT) STRICT; CREATE INDEX ix ON t(v);',
                'CREATE TABLE "t"("v" ANY) STRICT; INSERT INTO t VALUES(1e999);'):
        successful(sql(other, "PRAGMA page_size=512;" + ddl))
        before = stamp(other)
        refuse(other)
        assert stamp(other) == before
        other.unlink()


def check_collision(path):
    session(path, CREATE, "ok")
    before = stamp(path)
    stage(path).symlink_to(path)
    results = session(path, ADD + READ + "SAVEPOINT s;" + ADD + "RELEASE s;" + READ +
                      "ROLLBACK TO s; RELEASE s;" + READ, "error rows ok changed error rows ok ok rows")
    assert all(results[i].startswith("publication failed:") for i in (0, 4))
    assert [results[i]["rows"] for i in (1, 5, 8)] == [[], [[1]], []]
    assert stamp(path) == before and stage(path).is_symlink()
    stage(path).unlink()
    path.chmod(0o400)
    if not os.access(path, os.W_OK):  # A privileged process may still have write access.
        results = session(path, ADD + READ, "error rows")
        assert results[0].startswith("publication failed:") and results[1]["rows"] == []
        assert stamp(path) == before and not stage(path).exists()


def check_same_value(sql, path):
    session(path, CREATE + ADD, "ok changed")
    path.chmod(0o640)
    before = stamp(path)
    counter, cookie = header(path)
    update = "UPDATE t SET x=1 WHERE rowid=1;"
    assert session(path, "BEGIN;" + update + "ROLLBACK;", "ok changed ok")[1] == "1"
    assert stamp(path) == before and path.stat().st_mode & 0o777 == 0o640
    assert session(path, update, "changed") == ["1"]
    assert path.stat().st_ino != before[0] and path.stat().st_mode & 0o777 == 0o600
    assert header(path) == (counter + 1, cookie)
    verify(sql, path, READ, "1\n")


def check_stale(directory):
    # Block on reporting BEGIN after file admission, before the edit. The
    # first line exceeds stdout's pipe and libc buffer combined.
    for change in ("bytes", "sidecar", "created"):
        path = directory / change
        if change != "created":
            session(path, CREATE, "ok")
        with subprocess.Popen([SHELL, "session", path], stdin=subprocess.PIPE, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            padding = "x" * (fcntl.fcntl(proc.stdout, fcntl.F_GETPIPE_SZ) + 65536)
            edit = CREATE if change == "created" else ADD
            proc.stdin.write("BEGIN /*" + padding + "*/;" + edit + "COMMIT;" + READ + "ROLLBACK;")
            proc.stdin.close()
            proc.stdin = None
            first = os.read(proc.stdout.fileno(), 1)
            assert first == b"{"
            if change == "bytes":
                m = path.stat()
                data = bytearray(path.read_bytes())
                data[63] ^= 1  # user_version, same size and mtime
                path.write_bytes(data)
                os.utime(path, ns=(m.st_atime_ns, m.st_mtime_ns))
            elif change == "sidecar":
                Path(str(path) + "-journal").touch()
            else:
                session(path, CREATE, "ok")
            before = stamp(path)
            out, err = proc.communicate(timeout=20)
            result = subprocess.CompletedProcess(proc.args, proc.returncode, first.decode() + out, err)
        details = responses(result, "ok ok error rows ok" if change == "created"
                            else "ok changed error rows ok")
        assert ("sidecar" if change == "sidecar" else "changed since") in details[2]
        assert details[3]["rows"] == ([] if change == "created" else [[1]])
        assert stamp(path) == before and not stage(path).exists()


def check_syscalls(sql, path):
    log = path.parent / "trace"
    trace = ["strace", "-f", "-qq", "-o", log, "-e", "trace=rename,renameat2,write,unlink,unlinkat"]
    session(path, CREATE, "error", trace + ["-e", "inject=renameat2:error=ENOSYS"])
    assert not path.exists() and not stage(path).exists()
    session(path, CREATE, "ok", trace)
    calls = log.read_text()
    assert calls.index("RENAME_NOREPLACE) = 0") < calls.index("write(1,")
    fail = trace + ["-e", "inject=rename:error=EIO:when=1"]
    before = stamp(path)
    primary, = session(path, ADD, "error", fail)
    assert stamp(path) == before and not stage(path).exists()
    both = fail + ["-e", "inject=unlink,unlinkat:error=EACCES"]
    errors = session(path, "BEGIN;" + ADD + "COMMIT;" + READ + "ROLLBACK;",
                     "ok changed error rows ok", both)
    assert errors[2].startswith(primary + " (staging cleanup failed:"), errors
    assert errors[3]["rows"] == [[1]] and stamp(path) == before
    assert stage(path).is_file()
    stage(path).unlink()
    results = session(path, "BEGIN; SAVEPOINT m;" + ADD + "COMMIT;" + READ + "RELEASE m; COMMIT;",
                      "ok ok changed error rows ok ok", fail)
    assert results[3].startswith("publication failed:") and results[4]["rows"] == [[1]]
    assert header(path) == (2, 1)
    session(path, ADD, "changed", trace)
    calls = log.read_text()
    assert calls.index("rename(") < calls.index("write(1,")
    verify(sql, path, READ, "1\n1\n")
    print("Rename ordering, injected creation/replacement/cleanup failures and COMMIT retry passed.")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        sql = oracle(directory)
        check_crud(sql, directory / "catalog")
        check_import(sql, directory / "import")
        check_sample(sql, directory / "sample")
        check_framing(sql, directory / "framing")
        check_opener_stop(sql, directory / "openers")
        check_limits(sql, directory / "limits")
        check_admission(sql, directory)
        check_collision(directory / "collision")
        check_same_value(sql, directory / "same")
        check_stale(directory)
        if "--trace" in sys.argv:
            check_syscalls(sql, directory / "fault")
        assert not list(directory.glob("*.sqlite-lean-stage"))
    print("Packed file sessions, SQLite 3.54.1 integrity, admission and stale snapshot checks passed.")


if __name__ == "__main__":
    main()
