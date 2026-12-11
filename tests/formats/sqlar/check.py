"""Black-box contract tests. No imports from the adapter or generated expectations."""
import contextlib
import hashlib
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import zlib

LEAN = Path(".lake/build/bin/sqlar-lean").resolve()
SQLITE = Path(sys.argv[1]).resolve()
SQLAR = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
COUNT = 0
MTIME = 1700000000
BINARY = b"\xff\0\x80\r\n"
BIG = bytes(range(256)) * 64
SCHEMA = "CREATE TABLE sqlar(name TEXT PRIMARY KEY,mode INT,mtime INT,sz INT,data BLOB)"


def run(*args, status=0, cwd=".", env=None):
    global COUNT
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=30, stdin=subprocess.DEVNULL)
    assert p.returncode == status, (args, p.returncode, p.stdout, p.stderr)
    assert (p.stderr and not p.stdout) if status else not p.stderr, (args, p.stdout, p.stderr)
    COUNT += 1
    return p.stdout.decode()


def cli(*args, **kw):
    return run(LEAN, *args, **kw)


def ar(flags, *args, **kw):
    return cli("ar", "-" + flags + "f", "mine.db", *args, **kw)


def sql(db, stmt, *args):
    with contextlib.closing(sqlite3.connect(db)) as conn, conn:
        return conn.execute(stmt, args).fetchall()


def rows(db):
    return sql(db, "SELECT name,mode,mtime,sz,data FROM sqlar ORDER BY name")


def other(db):
    return (sql(db, "SELECT type,name,sql FROM sqlite_schema WHERE tbl_name!='sqlar' ORDER BY name"),
            sql(db, "SELECT rowid,* FROM notes ORDER BY rowid"),
            sql(db, "SELECT * FROM tags ORDER BY k"))


def fixture():
    Path("folder").mkdir(mode=0o750)
    # A setgid temporary parent passes that bit to mkdir even with umask 022.
    Path("folder").chmod(0o750)
    for name, data in [("binary", BINARY), ("empty", b""), ("zip", BIG), ("Ω 🐾", b"utf8")]:
        f = Path("folder", name)
        f.write_bytes(data)
        f.chmod(0o640)
    Path("folder/link").symlink_to("binary")
    for p in [*Path("folder").iterdir(), Path("folder")]:
        os.utime(p, (MTIME, MTIME), follow_symlinks=False)
    run(SQLITE, "pure.db", ".ar -c folder")
    shutil.copyfile("pure.db", "mixed.db")
    run(SQLITE, "mixed.db", """
        CREATE TABLE notes(v, m TEXT);
        INSERT INTO notes(rowid,v,m) VALUES (42,X'00ff',NULL), (72,1.25,'xyz');
        CREATE INDEX ix ON notes(m);
        CREATE TABLE tags(k INT PRIMARY KEY, b BLOB) WITHOUT ROWID;
        INSERT INTO tags VALUES (1,zeroblob(12000));
    """)
    assert rows("pure.db") == rows("mixed.db")
    records = {r[0]: r[1:] for r in rows("pure.db")}
    assert records["folder"] == (0o40750, MTIME, 0, None)
    assert records["folder/link"] == (0o120777, MTIME, -1, "binary")
    assert records["folder/empty"] == (0o100640, MTIME, 0, b"")
    assert records["folder/binary"] == (0o100640, MTIME, len(BINARY), BINARY)
    assert zlib.decompress(records["folder/zip"][3]) == BIG
    for db in ("pure.db", "mixed.db"):
        assert cli("-l", db).splitlines() == sorted(records)
        for v in ("", "v"):
            assert cli("ar", f"-t{v}f", db).splitlines() == sorted(
                run(SQLITE, db, ".ar -t" + v).splitlines(), key=lambda s: s[s.index("folder"):])
    assert cli("-lv", "mixed.db") == cli("-lv", "pure.db")
    shutil.copyfile("mixed.db", "mine.db")


def native_matrix():
    # The opt-in path must work without Python, SQLite, or zlib commands.
    def native(*args, **kw):
        return run(LEAN, *args, env=dict(os.environ, PATH="/dev/null"), **kw)

    shutil.copyfile("mixed.db", "deep.db")
    # Force an interior catalog, a relocated SQLAR root and an archive
    # overflow chain. The invalid UTF-8 is in an unrelated table only.
    run(SQLITE, "deep.db", "DROP TABLE sqlar;" +
        "".join(f"CREATE TABLE t{i}(a TEXT);" for i in range(30)) +
        "INSERT INTO t1 VALUES(CAST(X'ff' AS TEXT));", ".ar -c folder")
    assert sql("deep.db", "SELECT rootpage FROM sqlite_schema WHERE name='sqlar'")[0][0] != 2
    assert Path("deep.db").read_bytes()[100] == 5
    fixed = zlib.compressobj(strategy=zlib.Z_FIXED)
    packed = fixed.compress(BIG) + fixed.flush()
    for name, raw, stored in [("fixed", BIG, packed), ("raw", BIG, BIG),
                              ("looks-packed", packed, packed)]:
        sql("deep.db", "INSERT INTO sqlar VALUES(?,33152,-1,?,?)", name, len(raw), stored)
        assert run(SQLITE, "deep.db", "SELECT hex(sqlar_uncompress(data,sz)) FROM sqlar "
                   f"WHERE name='{name}'").strip() == raw.hex().upper()

    databases = ["pure.db", "mixed.db", "deep.db"]
    if SQLAR:
        run(SQLAR, "native-ref.db", "folder")
        databases.append("native-ref.db")
    for db in databases:
        before = Path(db).read_bytes()
        for v in ("", "v"):
            args = ("-l" + v, db)
            result = native("--native", *args)
            assert result == cli(*args)
            if SQLAR:
                assert result == run(SQLAR, *args)
            args = ("-t" + v + "f", db)
            actual = native("ar", "--native", *args)
            assert actual == cli("ar", *args)
            # SQLite sometimes returns insertion order, e.g. for -tv.
            assert sorted(actual.splitlines()) == sorted(run(SQLITE, db, ".ar -t" + v).splitlines())
        assert Path(db).read_bytes() == before

    assert native("ar", "--native", "-tgnf", "mixed.db", "*/[bz]*") == cli(
        "ar", "-tgnf", "mixed.db", "*/[bz]*")
    assert native("--native", "-l", "mixed.db", "absent") == ""
    native("ar", "--native", "-tf", "mixed.db", "absent", status=1)
    run(SQLITE, "mixed.db", ".ar -t absent", status=1)
    for flags in ["-cf", "-if", "-uf", "-rf", "-xf", "-xnf"]:
        native("ar", "--native", flags, "mixed.db", "folder", status=2)
    for args in [["never", "folder"], ["-x", "mixed.db"], ["-d", "mixed.db", "folder"]]:
        native("--native", *args, status=2)
    native("--native", "-l", "never", status=1)
    assert not Path("never").exists()

    # Alias an unrelated catalog root to a non-root SQLAR child. Both
    # cursor scans can succeed independently. Partial ownership must fail.
    db = "overlap.db"
    shutil.copyfile("mixed.db", db)
    buf = Path(db).read_bytes()
    root = sql(db, "SELECT rootpage FROM sqlite_schema WHERE name='sqlar'")[0][0]
    offset = (root - 1) * int.from_bytes(buf[16:18], "big")
    assert buf[offset] == 5
    child = int.from_bytes(buf[offset + 8:offset + 12], "big")
    with contextlib.closing(sqlite3.connect(db)) as c, c:
        c.execute("PRAGMA writable_schema=ON")
        c.execute("UPDATE sqlite_schema SET rootpage=? WHERE name='notes'", (child,))
    native("--native", "-l", db, status=1)

    db = "clean.db"
    shutil.copyfile("pure.db", db)
    sql(db, "DELETE FROM sqlar")
    assert sql(db, "PRAGMA freelist_count")[0][0] > 0
    assert native("--native", "-l", db) == ""
    sql(db, "INSERT INTO sqlar VALUES('bad',33152,0,100,X'ff')")
    native("--native", "-l", db, status=1)
    cli("-l", db, status=1)
    run(SQLITE, db, "SELECT sqlar_uncompress(data,sz) FROM sqlar", status=1)
    # Valid but outside the native compressed-input budget.
    large = hashlib.shake_128(b"sqlar").digest(18000) * 2
    enc = zlib.compress(large)
    assert 16384 < len(enc) < len(large)
    sql(db, "UPDATE sqlar SET sz=?,data=?", len(large), enc)
    native("--native", "-l", db, status=1)
    assert cli("-l", db) == "bad\n"

    for suffix in ("-journal", "-shm", "-wal"):
        p = Path("mixed.db" + suffix)
        p.symlink_to("absent")
        native("--native", "-l", "mixed.db", status=1)
        p.unlink()
    Path("aliased").symlink_to("mixed.db")
    native("--native", "-l", "aliased", status=1)
    Path("trailing").write_bytes(Path("pure.db").read_bytes() + bytes(512))
    native("--native", "-l", "trailing", status=1)
    run(SQLITE, "no-sqlar", "CREATE TABLE unrelated(x)")
    native("--native", "-l", "no-sqlar", status=1)
    run(SQLITE, "no-sqlar", ".ar -t", status=1)


def operation_matrix():
    initial = rows("mine.db")
    extras = other("mine.db")
    assert cli("ar", "tf", "mine.db") == cli("-l", "mine.db")
    assert cli("ar", "cnfC", "new", ".", "folder/binary") == "PUT folder/binary\n"
    assert ar("t", "folder/") == cli("-l", "mine.db")
    assert cli("-l", "mine.db", "folder") == "folder\n"
    assert cli("-l", "mine.db", "absent") == ""
    for pattern in ("*/[b-z]*", "*/[^z]*", "*/[Ω]*", "*/*?", "*/[]b]i*", "*/**"):
        actual = ar("tg", pattern).splitlines()
        assert actual == sorted(run(SQLITE, "mine.db", ".ar -tg " + pattern).splitlines())
        if SQLAR:
            assert actual == run(SQLAR, "-l", "mine.db", pattern).splitlines()
    assert cli("-l", "mine.db", "*[bad") == ""
    assert ar("tg", "*/b?na*y") == "folder/binary\n"
    assert ar("t", "folder/Ω 🐾") == "folder/Ω 🐾\n"
    ar("t", "absent", status=1)
    ar("r", "folder", "absent", status=1)
    assert rows("mine.db") == initial
    assert ar("tn") == ar("t")
    assert ar("un", "folder") == ""
    assert ar("xn", "folder/binary") == "EXTRACT folder/binary\n"
    Path("dst").mkdir()
    assert ar("xv", "-C", "dst") == cli("-l", "mine.db")
    for name, mode, mtime, _, _ in initial:
        out = Path("dst", name)
        assert (out.lstat().st_mode, out.lstat().st_mtime) == (mode, mtime)
        if out.is_symlink():
            assert os.readlink(out) == "binary"
        elif out.is_file():
            assert out.read_bytes() == Path(name).read_bytes()
    assert ar("rn", "folder/zip") == "DELETE folder/zip\n"
    assert ar("in", "folder/zip") == "PUT folder/zip\n"
    assert rows("mine.db") == initial
    cli("ar", "-cnf", "none.db", "folder")
    assert not Path("none.db").exists()

    # SQLite's SQL guard ignores size. Compare unchanged, mode-only and time-only updates.
    shutil.copyfile("mixed.db", "oracle.db")
    for mode, t in [(0o640, MTIME), (0o600, MTIME), (0o600, MTIME + 1)]:
        f = Path("folder/empty")
        f.write_bytes(b"changed")
        f.chmod(mode)
        os.utime(f, (t, t))
        assert ar("uv", "folder/empty") == run(SQLITE, "oracle.db", ".ar -uv folder/empty")
        assert rows("mine.db") == rows("oracle.db")
        assert other("mine.db") == extras
    for flag, names in [("i", "folder/empty"), ("r", "folder"), ("c", "folder")]:
        ar(flag, names)
        run(SQLITE, "oracle.db", ".ar -" + flag + " " + names)
        assert rows("mine.db") == rows("oracle.db")
        assert other("mine.db") == extras
    assert cli("-d", "mine.db", "*/zip") == "DELETE folder/zip\n"
    cli("-n", "mine.db", "folder/zip")
    assert sql("mine.db", "SELECT data FROM sqlar WHERE name='folder/zip'") == [(BIG,)]
    assert other("mine.db") == extras
    cli("ar", "--create", "--file", "mine.db", "--directory", "dst", "folder")
    assert rows("mine.db") == initial and other("mine.db") == extras
    Path("by_sqlite").mkdir()
    run(SQLITE, "mine.db", ".ar -x -C by_sqlite")
    assert Path("by_sqlite/folder/zip").read_bytes() == BIG
    assert Path("by_sqlite/folder/empty").read_bytes() == b""
    assert os.readlink("by_sqlite/folder/link") == "binary"
    ar("c")
    assert not rows("mine.db") and other("mine.db") == extras
    sql("mine.db", "DROP TABLE sqlar")
    ar("i", "folder/binary")
    assert other("mine.db") == extras
    Path("implicit").mkdir()
    cli("-xC", "implicit", "mine.db")
    assert Path("implicit/folder/binary").read_bytes() == BINARY


def refusals():
    assert "no-compress" in cli("--help") and "dryrun" in cli("ar", "-h")
    for args in [[], ["-e", "a"], ["-ee", "a"], ["ar", "-a", "a"], ["ar", "-x"],
                 ["ar", "-f", "a"], ["ar", "-cif", "a"], ["ar", "-rf", "a"], ["-d", "a"],
                 ["-lx", "a"], ["-ln", "a"], ["a"], ["ar", "-igf", "a", "b"]]:
        cli(*args, status=2)
    cli("-l", "missing", status=1)
    cli("missing", "folder", "no-file", status=1)
    cli("missing", "../folder", status=1)
    cli("-l", "pure.db", b"\xff", status=1)
    os.mkfifo("fifo")
    cli("missing", "fifo", status=1)
    assert not Path("missing").exists()
    Path("-item'").write_bytes(BINARY)
    cli("special.db", "--", "-item'")
    assert cli("-l", "special.db", "--", "-item'") == "-item'\n"

    Path("sandbox").mkdir()
    Path("outside").mkdir()
    for target in ("../outside", "../absent"):
        Path("sandbox/folder").symlink_to(target)
        cli("-xC", "sandbox", "pure.db", status=1)
        assert os.readlink("sandbox/folder") == target
        Path("sandbox/folder").unlink()
    Path("redirect").symlink_to("outside")
    cli("-xC", "redirect", "pure.db", status=1)
    cli("missing", "redirect/no-file", status=1)
    assert not list(Path("outside").iterdir())
    cli("-xC", "sandbox", "pure.db", "folder/link", status=1)
    cli("-xC", "dst", "pure.db", status=1)
    assert Path("dst/folder/binary").read_bytes() == BINARY
    for target in ("../outside", "/abs", "a/../b", "dangling", "link"):
        sql("pure.db", "UPDATE sqlar SET data=? WHERE sz=-1", target)
        cli("-l", "pure.db")
        cli("-xC", "sandbox", "pure.db", status=1)
    assert not list(Path("sandbox").iterdir())

    old = rows("mine.db")
    extras = other("mine.db")
    ar("i", "folder", "missing", status=1)
    ar("i", "folder", "folder/binary", status=1)
    sql("mine.db", "CREATE TRIGGER bad AFTER DELETE ON sqlar BEGIN DELETE FROM notes; END")
    ar("r", "folder/binary", status=1)
    sql("mine.db", "DROP TRIGGER bad")
    assert other("mine.db") == extras and rows("mine.db") == old
    sql("mine.db", "CREATE TABLE refs(n TEXT REFERENCES sqlar(name) ON DELETE CASCADE)")
    sql("mine.db", "INSERT INTO refs VALUES('folder/binary')")
    ar("r", "folder/binary", status=1)
    assert rows("mine.db") == old and sql("mine.db", "SELECT n FROM refs") == [("folder/binary",)]
    Path("mine.db-journal").symlink_to("absent")
    ar("t", status=1)
    Path("mine.db-journal").unlink()


def malformed():
    db = "bad.db"
    sql(db, SCHEMA)
    reg = 0o100600
    compressed = zlib.compress(bytes(120))
    invalid = [(n, reg, 0, 0, b"") for n in
               (None, b"a", "", ".", "..", "/root", "a/..", "a//b", "a/", "a/./b",
                "a/../b", "nul\0name", "C:a", "a\\b", "line\nbreak", "x" * 256)]
    invalid += [("bad", mode, t, size, data) for mode, t, size, data in [
        (reg, None, 0, b""), (reg, 1.5, 0, b""), (-1, 0, 0, b""), (0, 0, 0, None),
        (reg, 0, 0, None), (reg, 0, 0, ""), (reg, 0, 0, 1), (0o40700, 0, 0, b""),
        (0o120777, 0, 1, "a"), (0o120777, 0, -1, b"a"), (0o120777, 0, -1, "a\0b"),
        (reg, 0, 119, compressed), (reg, 0, 121, compressed), (reg, 0, 100, b"bad"),
        (reg, 0, 120, compressed[:-1]), (reg, 0, 120, compressed + b"junk"),
        (reg, 0, 1, b"large"), (reg, 0, 2**40, compressed)]]
    for row in invalid:
        sql(db, "DELETE FROM sqlar")
        sql(db, "INSERT INTO sqlar VALUES(?,?,?,?,?)", *row)
        cli("-xC", "sandbox", db, status=1)
        cli("--native", "-l", db, status=1)
    sql(db, "DELETE FROM sqlar")
    sql(db, "INSERT INTO sqlar VALUES(CAST(X'ff' AS TEXT),33152,0,0,X'')")
    cli("-l", db, status=1)
    cli("--native", "-l", db, status=1)
    sql(db, "DELETE FROM sqlar")
    sql(db, "INSERT INTO sqlar VALUES('a',41471,0,-1,'b'),('a/x',33152,0,0,X'')")
    cli("-l", db, status=1)
    cli("--native", "-l", db, status=1)
    assert not list(Path("sandbox").iterdir())
    sql(db, "DELETE FROM sqlar")
    sql(db, "INSERT INTO sqlar VALUES('plain',?,0,?,?)", reg | 0o6000, len(compressed), compressed)
    cli("-xC", "sandbox", db)
    assert Path("sandbox/plain").read_bytes() == compressed
    assert Path("sandbox/plain").stat().st_mode == reg
    sql(db, "DROP TABLE sqlar")
    sql(db, SCHEMA.replace("PRIMARY KEY", "PRIMARY KEY COLLATE NOCASE"))
    cli("-l", db, status=1)
    cli("--native", "-l", db, status=1)
    Path("broken").write_bytes(b"not SQLite")
    cli("-l", "broken", status=1)
    cli("--native", "-l", "broken", status=1)


def standalone():
    for flags in ("-v", "-nv"):
        expected = run(SQLAR, flags, "up.db", "folder")
        actual = cli(flags, "ours.db", "folder")
        assert sorted(actual.splitlines()) == sorted(expected.splitlines())
        assert rows("up.db") == rows("ours.db")
        assert cli("-lv", "up.db") == run(SQLAR, "-lv", "ours.db")
        for args in [("-lv",), ("-l",), ("-dv",)]:
            assert cli(*args, "up.db", "*/?ip") == run(SQLAR, *args, "ours.db", "*/?ip")
        assert rows("up.db") == rows("ours.db")
    # Cross-read archives produced by the other tool.
    Path("byref").mkdir()
    Path("bylean").mkdir()
    cli("ours.db", "folder/zip")
    run(SQLAR, "up.db", "folder/zip")
    run(SQLAR, "-x", "../ours.db", cwd="byref")
    cli("-xC", "bylean", "up.db")
    for root in ("byref", "bylean"):
        assert Path(root, "folder/binary").read_bytes() == BINARY
        assert Path(root, "folder/zip").read_bytes() == BIG
        assert os.readlink(Path(root, "folder/link")) == "binary"


with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    os.umask(0o022)
    fixture()
    native_matrix()
    operation_matrix()
    refusals()
    malformed()
    if SQLAR:
        standalone()
    print(f"SQLAR passed {COUNT} process checks (SQLite shell" +
          (" and standalone sqlar" if SQLAR else "") +
          f", runtime SQLite {sqlite3.sqlite_version}, zlib {zlib.ZLIB_RUNTIME_VERSION})")
