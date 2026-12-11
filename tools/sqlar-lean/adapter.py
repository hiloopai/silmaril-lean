"""Trusted snapshot and effect interpreter. Invoked over private pipes by SqlarLean."""
import contextlib
import json
import os
from pathlib import Path
import re
import sqlite3
import stat
import sys
import tempfile
import zlib

SCHEMA = "CREATE TABLE sqlar(name TEXT PRIMARY KEY, mode INT, mtime INT, sz INT, data BLOB)"
MAX_BYTES = 16 * 1024 * 1024
DIR = os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY


def require(condition, message):
    if not condition:
        raise ValueError(message)


@contextlib.contextmanager
def directory(path, base=None):
    """Pin every component, including those of the caller's root."""
    fd = os.open("/" if path.startswith("/") else ".", DIR, dir_fd=base)
    try:
        for part in path.split("/"):
            if part in ("", "."):
                continue
            require(part != "..", "parent traversal")
            child = os.open(part, DIR, dir_fd=fd)
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


def check_schema(db, adds):
    require(db.execute("PRAGMA encoding").fetchone() == ("UTF-8",), "expected UTF-8 database")
    objects = db.execute(
        "SELECT type,name,sql FROM main.sqlite_schema WHERE tbl_name='sqlar' COLLATE NOCASE"
    ).fetchall()
    if not objects:
        require(adds, "missing sqlar table")
        return False
    # Accept only the two reference DDLs modulo whitespace, case and line comments.
    def tokens(sql):
        return re.findall(r"[a-z]+|[^\s]", re.sub(r"--[^\n]*", "", sql).lower(), flags=re.ASCII)

    require(len(objects) == 2 and ("index", "sqlite_autoindex_sqlar_1", None) in objects and
            any(kind == "table" and name == "sqlar" and tokens(sql) == tokens(SCHEMA)
                for kind, name, sql in objects), "unsupported sqlar schema or dependent object")
    return True


def send(value):
    sys.stdout.buffer.write(json.dumps(value).encode() + b"\n")


def snapshot(rows, source, compress):
    """JSON header followed by exact-length binary frames. Retain the same bytes for replay."""
    cache = {}
    left = MAX_BYTES
    for name, mode, mtime, size, data in rows:
        require(isinstance(name, str) and all(type(x) is int for x in (mode, mtime, size)),
                "invalid metadata storage class")
        require(name not in cache and len(cache) < 1024 and len(name.encode()) <= 4095,
                "duplicate name or oversized tree")
        left -= max(size, 0)
        require(left >= 0, "oversized contents")
        raw, packed, target = b"", b"", None
        if isinstance(data, bytes):
            tag = "blob"
            require(len(data) <= size, "oversized blob")
            if len(data) == size:
                raw = data
                packed = zlib.compress(raw) if source and compress else raw
            else:
                require(not source, "source size changed")
                decoder = zlib.decompressobj()
                raw = decoder.decompress(data, size + 1)
                require(decoder.eof and not decoder.unused_data and len(raw) == size,
                        "invalid compressed member")
                packed = data
        elif isinstance(data, str):
            tag, target = "text", data
            require(len(target.encode()) <= 4095, "oversized link")
        else:
            require(data is None, "invalid data storage class")
            tag = "null"
        send(dict(name=name, mode=mode, mtime=mtime, size=size, tag=tag, target=target,
                  raw=len(raw), packed=len(packed)))
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.write(packed)
        cache[name] = (mode, mtime, size, raw if tag == "blob" else data, packed)
    send(None)
    return cache


def scan(root, name, archive):
    require(len(name.split("/")) <= 64, "source too deep")
    parent, leaf = os.path.split(name)
    with directory(parent, root) as fd:
        st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
        meta = name, st.st_mode, st.st_mtime_ns // 10**9
        if stat.S_ISLNK(st.st_mode):
            yield (*meta, -1, os.readlink(leaf, dir_fd=fd))
        elif stat.S_ISREG(st.st_mode):
            require(st.st_size <= MAX_BYTES, "oversized file")
            flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
            with os.fdopen(os.open(leaf, flags, dir_fd=fd), "rb") as f:
                now = os.fstat(f.fileno())
                require(os.path.samestat(st, now) and
                        (archive is None or not os.path.samestat(now, archive)),
                        "changed source or archive itself")
                data = f.read(st.st_size + 1)
                require(len(data) == st.st_size, "source size changed")
            yield (*meta, len(data), data)
        else:
            require(stat.S_ISDIR(st.st_mode), "unsupported source type")
            yield (*meta, 0, None)
            with directory(leaf, fd) as child:
                for item in sorted(os.listdir(child)):
                    yield from scan(root, name + "/" + item, archive)


def metadata(fd, mode, mtime):
    os.fchmod(fd, mode & 0o777)
    os.utime(fd, ns=(mtime * 10**9,) * 2)
    require(os.fstat(fd).st_mtime_ns == mtime * 10**9, "mtime outside filesystem range")


def install(root, names, cache, reserved):
    dirs = set()
    top = set()
    for name in names:
        parts = name.split("/")
        require(all(p not in ("", ".", "..") for p in parts), "unsafe member")
        top.add(parts[0])
        dirs.update("/".join(parts[:i]) for i in range(1, len(parts)))
        if cache[name][3] is None:
            dirs.add(name)
    with directory(root) as base:
        # A fresh top-level name implies freshness of every descendant.
        for name in top:
            require(name not in reserved, "reserved archive filename")
            try:
                os.stat(name, dir_fd=base, follow_symlinks=False)
            except FileNotFoundError:
                continue
            raise ValueError("destination already exists")
        for name in sorted(dirs):
            parent, leaf = os.path.split(name)
            with directory(parent, base) as fd:
                os.mkdir(leaf, 0o700, dir_fd=fd)
        for name in sorted(names, key=lambda n: isinstance(cache[n][3], str)):
            mode, mtime, _, data, _ = cache[name]
            parent, leaf = os.path.split(name)
            with directory(parent, base) as fd:
                if isinstance(data, bytes):
                    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
                    with os.fdopen(os.open(leaf, flags, 0o600, dir_fd=fd), "wb") as f:
                        f.write(data)
                        f.flush()
                        metadata(f.fileno(), mode, mtime)
                elif isinstance(data, str):
                    os.symlink(data, leaf, dir_fd=fd)
                    os.utime(leaf, ns=(mtime * 10**9,) * 2, dir_fd=fd, follow_symlinks=False)
                    st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
                    require(st.st_mtime_ns == mtime * 10**9, "link mtime outside filesystem range")
        for name in sorted(dirs.intersection(names), reverse=True):
            with directory(name, base) as fd:
                metadata(fd, *cache[name][:2])


def interpret(req):
    os.umask(0o077)
    require(os.path.basename(req["archive"]) not in ("", ".", ".."), "expected archive filename")
    path = Path(req["archive"]).absolute()
    adds, edit = req["adds"], req["edit"]
    reserved = [path.name + suffix for suffix in ("-wal", "-shm", "-journal")]
    require(not any(os.path.lexists(path.parent / n) for n in reserved), "SQLite sidecar present")
    original = path.lstat() if os.path.lexists(path) else None
    require(original is not None or adds, "archive does not exist")
    if original:
        require(stat.S_ISREG(original.st_mode) and original.st_nlink == 1,
                "expected regular unaliased archive")
        with open(path, "rb") as f:
            require(f.read(20)[18:20] == b"\x01\x01", "expected rollback-mode database")
    uri = path.as_uri() + ("?mode=rw" if edit else "?mode=ro") if original else ":memory:"
    with contextlib.closing(sqlite3.connect(uri, uri=True, isolation_level=None)) as db:
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("BEGIN IMMEDIATE" if edit else "BEGIN")
        exists = check_schema(db, adds)
        if edit:
            dependent = db.execute("""
                SELECT 1 FROM main.sqlite_schema AS s, pragma_foreign_key_list(s.name) AS fk
                WHERE s.type='table' AND fk."table"='sqlar' COLLATE NOCASE LIMIT 1
            """).fetchone()
            require(dependent is None, "foreign key references sqlar")
        db.setlimit(sqlite3.SQLITE_LIMIT_LENGTH, MAX_BYTES + 8192)
        require(db.execute("PRAGMA integrity_check(1)").fetchone() == ("ok",),
                "SQLite integrity check failed")
        rows = db.execute("SELECT name,mode,mtime,sz,data FROM main.sqlar ORDER BY name") if exists else []
        old = snapshot(rows, False, False)
        with directory(req["root"]) as root:
            sources = (r for n in req["sources"] for r in scan(root, n, original))
            disk = snapshot(sources, True, req["compress"])
        sys.stdout.buffer.flush()
        # No SQL writes or filesystem creation before the checked plan arrives.
        effects = json.loads(sys.stdin.buffer.readline())
        if edit:
            if not exists:
                db.execute(SCHEMA)
            db.executemany("DELETE FROM main.sqlar WHERE name=?", ((n,) for n in effects["erase"]))
            for name, packed in effects["put"]:
                mode, mtime, size, raw, candidate = disk[name]
                db.execute("INSERT OR REPLACE INTO main.sqlar VALUES(?,?,?,?,?)",
                           (name, mode, mtime, size, candidate if packed else raw))
        db.execute("COMMIT")
        if edit and not original:
            with tempfile.NamedTemporaryFile(dir=path.parent) as f:
                f.write(db.serialize())
                f.flush()
                os.link(f.name, path)
    if effects["write"]:
        install(req["root"], effects["write"], old, reserved)


if __name__ == "__main__":
    try:
        interpret(json.loads(sys.stdin.buffer.readline()))
    except Exception as error:
        print("sqlar-lean:", ascii(str(error)), file=sys.stderr)
        sys.exit(1)
