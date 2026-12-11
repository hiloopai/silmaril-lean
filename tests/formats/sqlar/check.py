"""Black-box contract tests. No imports from the adapter or generated expectations."""
import contextlib
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import zlib

LEAN = Path(".lake/build/bin/sqlar-lean").resolve()
SQLITE = Path(sys.argv[1]).resolve()
SQLAR = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
ADAPTER = Path("tools/sqlar-lean/adapter.py").resolve()
PEER = Path(__file__).with_name("peer.py").resolve()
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


def withhold_commit(req, packet):
    global COUNT
    db = req["archive"]
    initial, extras = rows(db), other(db)
    for reply in (b"", b"abort\n", b"commit"):
        data = (json.dumps(req) + "\n" + json.dumps(packet) + "\n").encode() + reply
        p = subprocess.run([sys.executable, "-I", ADAPTER], input=data, capture_output=True, timeout=30)
        assert p.returncode == 1 and b"edit not authorized" in p.stderr
        assert rows(db) == initial and other(db) == extras
        assert not Path(db + "-journal").exists()
        COUNT += 1


def replay_matrix():
    """Exercise both front ends and both sides of the removal handshake."""
    global COUNT
    db = "replay.db"
    shutil.copyfile("mixed.db", db)
    shutil.copyfile(db, "compare.db")
    initial, extras = rows(db), other(db)
    for args in [("-nd", db, "*"), ("--native", "-d", db, "*"),
                 ("ar", "-rtf", db, "folder"), ("ar", "-rnf", db)]:
        cli(*args, status=2, env=dict(os.environ, PATH="/dev/null"))
    for tool_args, shell_args in [
            (["ar", "rf", db, "folder/", "absent"], ".ar -r folder/ absent"),
            (["ar", "-rgf", db, "abs*"], ".ar -rg abs*")]:
        cli(*tool_args, status=1)
        run(SQLITE, "compare.db", shell_args, status=1)
    assert cli("ar", "rgnf", db, "*/[ez]*") == "DELETE folder/empty\nDELETE folder/zip\n"
    run(SQLITE, "compare.db", ".ar -rgn */[ez]*")
    assert rows(db) == rows("compare.db") == initial
    assert cli("-d", db, "abs*") == ""
    if SQLAR:
        assert run(SQLAR, "-d", "compare.db", "abs*") == ""
        assert cli("-dv", db, "*/Ω*", "*/empty") == run(
            SQLAR, "-dv", "compare.db", "*/Ω*", "*/empty")
        assert rows(db) == rows("compare.db")
    assert cli("ar", "-rgvf", db, "*/b*") == run(SQLITE, "compare.db", ".ar -rgv */b*") == ""
    assert rows(db) == rows("compare.db") and other(db) == other("compare.db") == extras
    assert cli("ar", "rf", db, "folder/") == run(SQLITE, "compare.db", ".ar -r folder/") == ""
    assert rows(db) == rows("compare.db") == [] and other(db) == extras

    # Feed the real adapter deletion keys but withhold commit authorization.
    shutil.copyfile("mixed.db", db)
    req = dict(archive=db, root=".", adds=False, edit=True, compress=True, sources=[])
    packet = dict(erase=["folder/binary", "folder/empty"], put=[], write=[])
    withhold_commit(req, packet)

    # Substitute a test peer that changes one byte of an otherwise valid
    # survivor. Even a successful exit by the peer cannot authorize stdout.
    Path("peer").mkdir()
    peer = Path("peer/python3")
    peer.write_text("#!" + sys.executable + "\n" + PEER.read_text())
    peer.chmod(0o700)
    cli("-d", db, "a", status=1, env=dict(os.environ, PATH=str(peer.resolve().parent)))
    assert Path("received").read_text() == "abort"

    # A failing stdout occurs after commit. The status cannot imply rollback.
    with open("/dev/full", "wb") as full:
        p = subprocess.run([LEAN, "-d", db, "folder/binary"], stdout=full,
                           stderr=subprocess.PIPE, timeout=30)
    assert p.returncode == 1 and p.stderr
    assert rows(db) == [r for r in initial if r[0] != "folder/binary"] and other(db) == extras
    COUNT += 1


def put_matrix():
    global COUNT
    db, ref = "put.db", "ref-put.db"
    for path in (db, ref):
        shutil.copyfile("mixed.db", path)
    initial, extras = rows(db), other(db)
    for name, data in [("z", BIG), ("A", BINARY)]:
        Path(name).write_bytes(data)
        os.utime(name, (MTIME, MTIME))
    for flag in ("i", "u"):
        cli("ar", f"-{flag}f", db, "missing", status=1)
        p = subprocess.run([SQLITE, ref, f".ar -{flag} missing"], capture_output=True, timeout=30)
        assert p.returncode == 1 and b"cannot stat file" in p.stdout and not p.stderr
        COUNT += 1
        assert cli("ar", f"-{flag}nf", db, "z", "A") == "PUT z\nPUT A\n"
        run(SQLITE, ref, f".ar -{flag}n z A")
        # Repeated sources fail even for a preview or an otherwise skipped update.
        for dry in ("", "n"):
            cli("ar", f"-{flag}{dry}f", db, "folder/zip", "folder/zip", status=1)
        run(SQLITE, ref, f".ar -{flag} folder/zip folder/zip")
    # Each input is a valid tree, but replacing a directory by a file would
    # leave a non-directory ancestor of untouched rows.
    Path("conflict").mkdir()
    Path("conflict/folder").write_bytes(BINARY)
    for flag in ("i", "u", "un"):
        cli("ar", f"-{flag}f", db, "-C", "conflict", "folder", status=1)
    assert rows(db) == rows(ref) == initial and other(db) == other(ref) == extras

    assert cli("ar", "-ivf", db, "z", "A") == run(SQLITE, ref, ".ar -iv z A") == "z\nA\n"
    assert rows(db) == rows(ref) and rows(db)[1:-1] == initial
    Path("A").write_bytes(BIG)
    os.utime("A", (MTIME, MTIME))  # Size changed, but the SQL update guard skips this key.
    os.utime("z", (MTIME + 1, MTIME + 1))
    assert cli("ar", "-unf", db, "z", "A") == "PUT z\n"
    assert rows(db) == rows(ref)
    assert cli("ar", "-uvf", db, "z", "A") == run(SQLITE, ref, ".ar -uv z A") == "z\n"
    assert rows(db) == rows(ref) and rows(db)[0][4] == BINARY
    assert other(db) == other(ref) == extras
    if SQLAR:
        cli(db, "missing", status=1)
        run(SQLAR, ref, "missing", status=1)
        assert cli("-nv", db, "z", "A") == run(SQLAR, "-nv", ref, "z", "A")
        assert rows(db) == rows(ref) and rows(db)[-1][4] == rows(db)[0][4] == BIG
        assert other(db) == other(ref) == extras

    # SQLAR readback alone cannot catch a trigger changing an unrelated table.
    old = rows(db)
    trigger = "CREATE TRIGGER side AFTER INSERT ON SQLAR BEGIN DELETE FROM notes; END"
    for path in (db, ref):
        sql(path, trigger)
    run(SQLITE, ref, ".ar -i folder/binary")
    assert rows(ref) == old and sql(ref, "SELECT * FROM notes") == []
    for flag in ("i", "u"):
        cli("ar", f"-{flag}f", db, "folder/binary", status=1)
    sql(db, "DROP TRIGGER side")
    sql(db, "CREATE TABLE incoming(n TEXT REFERENCES SQLAR(name) ON DELETE CASCADE)")
    sql(db, "INSERT INTO incoming VALUES('z')")
    for flag in ("i", "u"):
        cli("ar", f"-{flag}f", db, "z", status=1)
    assert sql(db, "SELECT * FROM incoming") == [("z",)]
    sql(db, "DROP TABLE incoming")
    assert rows(db) == old and other(db) == extras

    Path("A").write_bytes(b"replacement")
    withhold_commit(dict(archive=db, root=".", adds=True, edit=True, compress=True, sources=["A"]),
                    dict(erase=[], put=[["A", False]], write=[]))
    with open("/dev/full", "wb") as full:
        p = subprocess.run([LEAN, "-v", db, "A"], stdout=full, stderr=subprocess.PIPE, timeout=30)
    assert p.returncode == 1 and p.stderr
    assert rows(db)[0][4] == b"replacement" and rows(db)[1:] == old[1:] and other(db) == extras
    COUNT += 1


def put_peer():
    # All readback rows admit individually, even the alternative valid zlib encoding.
    peer = Path("peer/python3")
    for fault in ("encoding", "metadata", "order", "duplicate", "missing", "none"):
        Path("received").unlink(missing_ok=True)
        success = fault == "none"
        out = cli("ar", "-uvf", "put.db", "a", status=0 if success else 1,
                  env=dict(os.environ, PATH=str(peer.resolve().parent), FAULT=fault))
        assert out == ("a\n" if success else "")
        if fault == "duplicate":
            assert not Path("received").exists()  # Rejected during snapshot decoding.
        else:
            assert Path("received").read_text() == ("commit" if success else "abort")


def source_peer():
    global COUNT
    env = dict(os.environ, PATH=str(Path("peer").resolve()))
    args = ["ar", "-inf", "put.db", "z", "a"]
    assert cli(*args, env=dict(env, FAULT="good")) == "PUT z\nPUT a\n"
    for reason, faults in [
            ("truncated payload", ["short-envelope", "short-body"]),
            ("invalid snapshot envelope", ["too-many", "too-large"]),
            ("invalid source snapshot", [
                "too-few", "absent-frame", "suffix", "partial-raw", "partial-packed",
                "no-lf", "header-limit", "bad-json", "bad-utf8", "missing-field", "unknown-field",
                "repeated-field", "negative", "huge", "wrong-size", "bad-mode", "bad-tag",
                "target", "hidden-data", "wrong-codec", "duplicate", "duplicate-child", "unrequested", "reversed",
                "missing-root"]),
            ("unexpected trailing interpreter output", ["extra-output"])]:
        for fault in faults:
            p = subprocess.run([LEAN, *args], capture_output=True, timeout=30, env=dict(env, FAULT=fault))
            assert p.returncode == 1 and not p.stdout and reason.encode() in p.stderr, (fault, p)
            COUNT += 1


def framed_sources():
    global COUNT
    db, ref = "framed.db", "framed-ref.db"
    for path in (db, ref):
        shutil.copyfile("mixed.db", path)
    initial, extras = rows(db), other(db)
    folder = Path("frames")
    folder.mkdir()
    folder.chmod(0o750)
    (folder / 'q"Ω').write_bytes(BINARY * 500)
    (folder / "link").symlink_to('q"Ω')
    for path in [*folder.iterdir(), folder]:
        os.utime(path, (MTIME, MTIME), follow_symlinks=False)

    # Failure after a valid directory operand still leaves both tables alone.
    cli("ar", "-if", db, "frames", "missing", status=1)
    p = subprocess.run([SQLITE, ref, ".ar -i frames missing"], capture_output=True, timeout=30)
    assert p.returncode == 1 and b"cannot stat file" in p.stdout and not p.stderr
    COUNT += 1
    if SQLAR:
        cli(db, "frames", "missing", status=1)
        run(SQLAR, ref, "frames", "missing", status=1)
    assert rows(db) == rows(ref) == initial and other(db) == other(ref) == extras
    out = cli("ar", "-ivf", db, "frames", "folder/empty")
    assert out == 'frames\nframes/link\nframes/q"Ω\nfolder/empty\n'
    # The shell's directory enumeration order is host-dependent.
    assert sorted(out.splitlines()) == sorted(run(SQLITE, ref, ".ar -iv frames folder/empty").splitlines())
    assert rows(db) == rows(ref) and other(db) == other(ref) == extras
    if SQLAR:
        cli("-n", db, "frames")
        run(SQLAR, "-n", ref, "frames")
        assert rows(db) == rows(ref) and other(db) == other(ref) == extras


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


def one_file():
    global COUNT
    # All paths, including would-be traversal destinations, are under the
    # suite's disposable directory. Only fresh, safe keys go to references.
    db = "flat.db"
    shutil.copyfile("mixed.db", db)
    examples = [("raw", BINARY, BINARY), ("packed", BIG, zlib.compress(BIG)), ("zero", b"", b"")]
    for key, data, stored in examples:
        sql(db, "INSERT INTO sqlar VALUES(?,?,?,?,?)", key, 0o100754, MTIME, len(data), stored)
    initial, extras = rows(db), other(db)
    for name in ("flat", "flat-ref", "flat-standalone", "errors"):
        Path(name).mkdir()
    for key, data, _ in examples:
        assert cli("ar", "-xnf", db, "-C", "flat", key) == f"EXTRACT {key}\n"
        assert not Path("flat", key).exists()
        out = cli("ar", "-xvf", db, "-C", "flat", key)
        assert out == key + "\n"
        assert run(SQLITE, db, f".ar -xv -C flat-ref {key}") == "flat-ref/" + out
        for root in ("flat", "flat-ref"):
            f = Path(root, key)
            assert f.read_bytes() == data and f.lstat().st_mode == 0o100754
            assert f.stat().st_mtime_ns == MTIME * 10**9
        if SQLAR:
            assert run(SQLAR, "-xv", "../" + db, key, cwd="flat-standalone") == out
            f = Path("flat-standalone", key)
            # This pinned standalone write_file sets mode but ignores mtime.
            assert f.read_bytes() == data and f.lstat().st_mode == 0o100754
    assert sorted(p.name for p in Path("flat").iterdir()) == ["packed", "raw", "zero"]

    dst = Path("errors/raw")
    dst.write_bytes(b"keep")
    dst.chmod(0o640)
    os.utime(dst, (MTIME - 1, MTIME - 1))
    cli("-xvC", "errors", db, "raw", status=1)
    assert dst.read_bytes() == b"keep" and dst.stat().st_mode == 0o100640
    assert dst.stat().st_mtime_ns == (MTIME - 1) * 10**9
    dst.unlink()
    dst.mkdir()
    cli("-xvC", "errors", db, "raw", status=1)
    dst.rmdir()
    for target in ("../flat/raw", "../never-created"):
        dst.symlink_to(target)
        cli("-xvC", "errors", db, "raw", status=1)
        assert os.readlink(dst) == target
        dst.unlink()
    assert Path("flat/raw").read_bytes() == BINARY and not Path("never-created").exists()
    assert rows(db) == initial and other(db) == extras

    for key in ("..", "../escaped", str(Path("escaped").resolve()), "a\\b", "C:leaf"):
        sql(db, "INSERT INTO sqlar VALUES(?,33152,0,0,X'')", key)
        # Even an unselected unsafe member invalidates the entire snapshot.
        cli("-xvC", "errors", db, "raw", status=1)
        sql(db, "DELETE FROM sqlar WHERE name=?", key)
    sql(db, "INSERT INTO sqlar VALUES('flat.db-wal',33152,0,0,X'')")
    cli("-xvC", "errors", db, "flat.db-wal", status=1)
    assert not list(Path("errors").iterdir()) and not Path("escaped").exists()

    # Limit only the child and its interpreter. A real Linux write/flush
    # error leaves decoded bytes on disk before either metadata operation.
    p = subprocess.run([LEAN, "-xvC", "errors", db, "packed"], capture_output=True, timeout=30,
                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (713, 713)))
    assert p.returncode == 1 and p.stderr and not p.stdout
    COUNT += 1
    partial = Path("errors/packed")
    assert partial.read_bytes() == BIG[:713] and partial.stat().st_mode == 0o100600
    cli("-xvC", "errors", db, "packed", status=1)
    assert partial.read_bytes() == BIG[:713]

    # Valid SQLAR seconds beyond the destination's range. Failure follows
    # the full write and chmod, whether utime raises or readback disagrees.
    sql(db, "UPDATE sqlar SET mode=?,mtime=? WHERE name='raw'", 0o106640, 2**63 - 1)
    cli("-xvC", "errors", db, "raw", status=1)
    assert dst.read_bytes() == BINARY and dst.stat().st_mode == 0o100640
    assert other(db) == extras


def flat_prefix():
    global COUNT
    db = "prefix.db"
    shutil.copyfile("../mixed.db", db)
    # Neither insertion nor operand order is snapshot order. Overlapping
    # selectors still emit each key once. Unselected links stay in the archive.
    records = {"z": b"last", "c": BIG, "a": BINARY, "b": b"", "out-Ω": b"end"}
    for k, data in records.items():
        sql(db, "INSERT INTO sqlar VALUES(?,?,?,?,?)", k, 0o100640, MTIME, len(data),
            zlib.compress(data) if k == "c" else data)
    initial, extras = rows(db), other(db)
    args = ["z", "c", "a", "b", "b"]

    def installed(root, keys):
        for k in keys:
            path = Path(root, k)
            assert path.lstat().st_mode == 0o100640 and path.stat().st_mtime_ns == MTIME * 10**9
            assert path.read_bytes() == records[k]

    for root in ("all", "all-ref", "blocked", "cut", "time", "exit", "trailing", "print"):
        Path(root).mkdir()
    assert cli("ar", "-xvf", db, "-C", "all", *args) == "a\nb\nc\nz\n"
    run(SQLITE, db, ".ar -x -C all-ref z c a b")
    for root in ("all", "all-ref"):
        assert sorted(os.listdir(root)) == list("abcz")
        installed(root, "abcz")

    # Occupancy at the last key blocks the whole batch before creation.
    Path("blocked/z").write_bytes(b"untouched")
    cli("ar", "-xvf", db, "-C", "blocked", *args, status=1)
    assert os.listdir("blocked") == ["z"] and Path("blocked/z").read_bytes() == b"untouched"

    p = subprocess.run([LEAN, "ar", "-xvf", db, "-C", "cut", *args], capture_output=True,
                       timeout=30, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (713, 713)))
    assert p.returncode == 1 and p.stderr and not p.stdout
    COUNT += 1
    assert sorted(os.listdir("cut")) == list("abc")
    installed("cut", "ab")
    assert Path("cut/c").read_bytes() == BIG[:713] and Path("cut/c").stat().st_mode == 0o100600
    sql(db, "UPDATE sqlar SET mtime=? WHERE name='c'", 2**63 - 1)
    cli("ar", "-xvf", db, "-C", "time", *args, status=1)
    assert sorted(os.listdir("time")) == list("abc")
    installed("time", "ab")
    assert Path("time/c").read_bytes() == BIG and Path("time/c").stat().st_mode == 0o100640
    sql(db, "UPDATE sqlar SET mtime=? WHERE name='c'", MTIME)

    # A wrapper forwards both pipes to the actual embedded adapter. Only
    # after it finishes successfully, inject a bad exit or trailing byte.
    shim = Path("late/python3")
    shim.parent.mkdir()
    shim.write_text('#!/bin/sh\n"$REAL_PYTHON" "$@" || exit $?\n'
                    'if [ "$FAULT" = exit ]; then exit 7; fi\nprintf x\n')
    shim.chmod(0o700)
    for fault, keys, reason in [("exit", ["a"], b"effect interpreter failed"),
                                ("trailing", args, b"unexpected trailing interpreter output")]:
        env = dict(os.environ, PATH=str(shim.parent.resolve()), REAL_PYTHON=sys.executable, FAULT=fault)
        p = subprocess.run([LEAN, "ar", "-xvf", db, "-C", fault, *keys],
                           capture_output=True, env=env, timeout=30)
        assert p.returncode == 1 and reason in p.stderr and not p.stdout
        COUNT += 1
        installed(fault, keys)

    # The file fits. The UTF-8 verbose line does not. Force a caught stdout
    # error halfway through Ω, without relying on an external output device.
    def output_limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (5, 5))

    with open("prefix.stdout", "wb") as sink:
        p = subprocess.run([LEAN, "-xvC", "print", db, "out-Ω"], stdout=sink, stderr=subprocess.PIPE,
                           timeout=30, preexec_fn=output_limit)
    assert p.returncode == 1 and p.stderr and Path("prefix.stdout").read_bytes() == b"out-\xce"
    COUNT += 1
    installed("print", ["out-Ω"])
    assert rows(db) == initial and other(db) == extras


def one_dir():
    global COUNT
    for root in ("empty", "ref-empty", "stand-empty", "pair", "ref", "stand",
                 "ok", "implicit", "blocked", "cut", "time"):
        Path(root).mkdir()
        Path(root).chmod(0o700)

    # One directory suffices to distinguish timestamp restoration.
    sql("empty.db", SCHEMA)
    sql("empty.db", "INSERT INTO sqlar VALUES('d',16872,456,0,NULL)")
    cli("-x", "../empty.db", cwd="empty")
    run(SQLITE, "../empty.db", ".ar -x", cwd="ref-empty")
    for root in ("empty", "ref-empty"):
        d = Path(root, "d")
        assert not os.listdir(d) and d.stat().st_mtime_ns == 456 * 10**9
    if SQLAR:
        run(SQLAR, "-x", "../empty.db", cwd="stand-empty")
        assert Path("stand-empty/d").stat().st_mtime_ns != 456 * 10**9

    # With a child before its explicit parent in rowid order, standalone
    # sqlar tries to mkdir d twice and leaves the child behind.
    sql("pair.db", SCHEMA)
    sql("pair.db", "INSERT INTO sqlar VALUES('d/x',33152,123,1,X'ff'),('d',16872,456,0,NULL)")
    cli("-x", "../pair.db", cwd="pair")
    run(SQLITE, "../pair.db", ".ar -x", cwd="ref")
    for root in ("pair", "ref"):
        d = Path(root, "d")
        assert d.stat().st_mode == 0o40750 and d.stat().st_mtime_ns == 456 * 10**9
        child = d / "x"
        assert child.read_bytes() == b"\xff" and child.stat().st_mode == 0o100600
        assert child.stat().st_mtime_ns == 123 * 10**9
    if SQLAR:
        p = subprocess.run([SQLAR, "-x", "../pair.db"], cwd="stand", capture_output=True, timeout=30)
        assert p.returncode == 1 and b"cannot make directory: d" in p.stderr and not p.stdout
        assert Path("stand/d/x").read_bytes() == b"\xff"
        COUNT += 1

    db = "tree.db"
    shutil.copyfile("../mixed.db", db)
    for name, mode, t, size, data in [
            ("d/z", 0o100644, MTIME + 1, len(BINARY), BINARY),
            ("d", 0o40750, MTIME - 1, 0, None),
            ("d/a", 0o100640, MTIME, len(BIG), zlib.compress(BIG))]:
        sql(db, "INSERT INTO sqlar VALUES(?,?,?,?,?)", name, mode, t, size, data)
    initial, extras = rows(db), other(db)

    def extract(root, *args, status=0):
        return cli("ar", "-xvf", db, "-C", root, *args, status=status)

    def check_files(root):
        d = Path(root, "d")
        assert sorted(os.listdir(d)) == ["a", "z"]
        for key, data, mode, t in [("a", BIG, 0o100640, MTIME), ("z", BINARY, 0o100644, MTIME + 1)]:
            f = d / key
            assert f.read_bytes() == data and f.stat().st_mode == mode and f.stat().st_mtime_ns == t * 10**9

    assert cli("ar", "-xnf", db, "-C", "ok", "d") == "EXTRACT d\nEXTRACT d/a\nEXTRACT d/z\n"
    assert not os.listdir("ok")
    assert extract("ok", "d/z", "d", "d/a") == "d\nd/a\nd/z\n"
    check_files("ok")
    assert Path("ok/d").stat().st_mode == 0o40750
    assert Path("ok/d").stat().st_mtime_ns == (MTIME - 1) * 10**9
    # Selection decides explicitness even when d is in the archive cache.
    assert extract("implicit", "d/z") == "d/z\n"
    assert Path("implicit/d").stat().st_mode == 0o40700
    assert Path("implicit/d/z").read_bytes() == BINARY and not Path("implicit/d/a").exists()
    Path("blocked/d").mkdir()
    extract("blocked", "d", status=1)
    assert not os.listdir("blocked/d")
    sql(db, "INSERT INTO sqlar VALUES('tree.db-wal',16872,456,0,NULL)")
    extract("blocked", "tree.db-wal", status=1)
    assert not Path("blocked/tree.db-wal").exists()
    sql(db, "DELETE FROM sqlar WHERE name='tree.db-wal'")

    p = subprocess.run([LEAN, "ar", "-xvf", db, "-C", "cut", "d"], capture_output=True, timeout=30,
                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (713, 713)))
    assert p.returncode == 1 and p.stderr and not p.stdout
    COUNT += 1
    assert Path("cut/d").stat().st_mode == 0o40700 and os.listdir("cut/d") == ["a"]
    assert Path("cut/d/a").read_bytes() == BIG[:713] and Path("cut/d/a").stat().st_mode == 0o100600
    sql(db, "UPDATE sqlar SET mtime=? WHERE name='d'", 2**63 - 1)
    extract("time", "d", status=1)
    check_files("time")
    assert Path("time/d").stat().st_mode == 0o40750
    sql(db, "UPDATE sqlar SET mtime=? WHERE name='d'", MTIME - 1)
    assert rows(db) == initial and other(db) == extras


def implicit_parents():
    global COUNT
    db = "tree.db"
    shutil.copyfile("../mixed.db", db)
    # This component is reserved only at the top. Both children share it.
    inner = "d/tree.db-wal"
    a, b = inner + "/a", inner + "/b"
    for row in [(b, 0o100644, 321, len(BINARY), BINARY),
                (inner, 0o40751, 456, 0, None),
                (a, 0o100640, 123, len(BIG), zlib.compress(BIG)),
                ("d", 0o40750, 789, 0, None),
                ("later/y", 0o100600, 999, 0, b""),
                ("tree.db-wal/x", 0o100600, 999, 0, b"")]:
        sql(db, "INSERT INTO sqlar VALUES(?,?,?,?,?)", *row)
    initial, extras = rows(db), other(db)
    for root in ("just", "ref", "stand", "outer", "inner", "both", "reserved", "cut", "time"):
        Path(root).mkdir()
        Path(root).chmod(0o700)

    def check_dir(root, key, mode, t=None):
        st = Path(root, key).stat()
        assert st.st_mode == 0o40000 + mode
        if t is not None:
            assert st.st_mtime_ns == t * 10**9

    def complete(root):
        for key, data, mode, t in [(a, BIG, 0o100640, 123), (b, BINARY, 0o100644, 321)]:
            f = Path(root, key)
            assert f.read_bytes() == data and f.stat().st_mode == mode and f.stat().st_mtime_ns == t * 10**9

    def stamp(key, t):
        sql(db, "UPDATE sqlar SET mtime=? WHERE name=?", t, key)

    # Both rows exist but neither directory is selected. Under umask 022
    # the references use 0755 for these parents. Lean enforces 0700.
    cli("-xC", "just", db, b)
    run(SQLITE, db, f".ar -x -C ref {b}")
    if SQLAR:
        run(SQLAR, "-x", "../" + db, b, cwd="stand")
    for root in ["just", "ref"] + (["stand"] if SQLAR else []):
        for key in ("d", inner):
            check_dir(root, key, 0o700 if root == "just" else 0o755)
        assert Path(root, b).read_bytes() == BINARY and not Path(root, a).exists()

    # Standalone selectors are exact here. Shell selection includes descendants.
    # An unselected row's timestamp must never reach the filesystem.
    stamp(inner, 2**63 - 1)
    assert cli("-xvC", "outer", db, b, "d", a, b) == f"d\n{a}\n{b}\n"
    check_dir("outer", "d", 0o750, 789)
    check_dir("outer", inner, 0o700)
    complete("outer")
    # With both selected, inner chmod succeeds and its timestamp fails.
    # Reverse finalization stops before the outer chmod.
    cli("ar", "-xvf", db, "-C", "time", "d", status=1)
    check_dir("time", "d", 0o700)
    check_dir("time", inner, 0o751)
    complete("time")
    stamp(inner, 456)
    stamp("d", 2**63 - 1)
    assert cli("ar", "-xvf", db, "-C", "inner", inner) == f"{inner}\n{a}\n{b}\n"
    check_dir("inner", "d", 0o700)
    check_dir("inner", inner, 0o751, 456)
    complete("inner")
    stamp("d", 789)
    cli("ar", "-xf", db, "-C", "both", "d")
    check_dir("both", "d", 0o750, 789)
    check_dir("both", inner, 0o751, 456)
    complete("both")

    cli("ar", "-xvf", db, "-C", "reserved", "d", "tree.db-wal/x", status=1)
    assert not os.listdir("reserved")
    # Even the rowless parent of a later file exists before the first write.
    p = subprocess.run([LEAN, "ar", "-xvf", db, "-C", "cut", "later/y", inner],
                       capture_output=True, timeout=30,
                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (713, 713)))
    assert p.returncode == 1 and p.stderr and not p.stdout
    COUNT += 1
    for key in ("d", inner, "later"):
        check_dir("cut", key, 0o700)
    assert not os.listdir("cut/later") and os.listdir(Path("cut", inner)) == ["a"]
    assert Path("cut", a).read_bytes() == BIG[:713] and Path("cut", a).stat().st_mode == 0o100600
    assert rows(db) == initial and other(db) == extras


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
    for target in ("../outside", str(Path("outside").resolve()), "a/../b", "dangling", "link"):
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
               (None, b"a", "", ".", "..", str(Path("escaped").resolve()), "a/..", "a//b", "a/", "a/./b",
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
    replay_matrix()
    put_matrix()
    put_peer()
    source_peer()
    framed_sources()
    operation_matrix()
    one_file()
    Path("prefix").mkdir()
    with contextlib.chdir("prefix"):
        flat_prefix()
    Path("one-dir").mkdir()
    with contextlib.chdir("one-dir"):
        one_dir()
    Path("parents").mkdir()
    with contextlib.chdir("parents"):
        implicit_parents()
    refusals()
    malformed()
    if SQLAR:
        standalone()
    print(f"SQLAR passed {COUNT} process checks (SQLite shell" +
          (" and standalone sqlar" if SQLAR else "") +
          f", runtime SQLite {sqlite3.sqlite_version}, zlib {zlib.ZLIB_RUNTIME_VERSION})")
