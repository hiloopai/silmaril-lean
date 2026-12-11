"""Check the opt-in clustered binding against a pinned shell on private files."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

DDL = 'CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID'
INSERT = "insert into t values(5,22,-3),(-2,11,7),(1,33,-3)"
PINS = {
    "source": "137670fb90a4dc5d2fa86c1f191d95491e2b966bbe97a87ef364c5698dda5f88",
    "place": "87c41bfa7539d041175574c207fd7c16fcc03c0f7f3a66c838000e3823d03694",
    "mapped": "b5d6800f6e7bec14bc6910354aefd809d58db2e260f291c83b9071b29171d8d6",
}
SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def check(shell, folder):
    def sql(file, statement, write=False):
        args = [shell, "-init", "/dev/null", "-batch", "-bail"]
        if not write:
            args.append("-readonly")
        return subprocess.check_output([*args, file, statement], text=True).splitlines()

    def create(name, ddl, inserts=INSERT):
        sql(folder / name, "pragma page_size=512; pragma auto_vacuum=none;"
            "pragma journal_mode=delete;" + ddl + ";" + inserts, True)

    assert sql(":memory:", "select sqlite_source_id()", True) == [SOURCE_ID]
    create("source", DDL)
    raw = (folder / "source").read_bytes()
    for name, pragma in [("place", ""), ("mapped", "pragma auto_vacuum=incremental;")]:
        (folder / name).write_bytes(raw)
        sql(folder / name, pragma + "vacuum main", True)
    for name, pin in PINS.items():
        db = folder / name
        assert hashlib.sha256(db.read_bytes()).hexdigest() == pin
        root = 3 if name == "mapped" else 2
        assert sql(db, "select type,name,tbl_name,rootpage,sql from sqlite_schema") == [
            f"table|t|t|{root}|{DDL}"]
        assert sql(db, "pragma index_xinfo(t)") == [
            "0|2|b|0|BINARY|1", "1|0|a|0|BINARY|1", "2|1|v|0|BINARY|0"]
        assert sql(db, "select a,v,b from t order by b,a") == ["1|33|-3", "5|22|-3", "-2|11|7"]

    create("key-order", DDL.replace('KEY("b", "a")', 'KEY("a", "b")'))
    create("type", DDL.replace('"v" INT', '"v" INTEGER'))
    create("secondary", DDL + '; CREATE INDEX "tv" ON "t"("v")')
    create("rowid", DDL.removesuffix(", WITHOUT ROWID"))
    create("alias", 'CREATE TABLE "t"("a" INTEGER PRIMARY KEY, "v" INT, "b" INT) STRICT')
    create("bounds", DDL.replace('"a"', '"x"'),
           "insert into t values(9223372036854775807,0,0),(-9223372036854775808,NULL,0)")
    for db in folder.iterdir():
        assert sql(db, "pragma quick_check; pragma integrity_check") == ["ok", "ok"]

    # These offsets and byte sequences are specific to the pinned two-page image.
    def replace(old, new):
        assert len(old) == len(new) and raw.count(old) == 1
        return raw.replace(old, new)

    def swap(buf, i):
        start = 512 + 8 + i * 2
        return buf[:start] + buf[start+2:start+4] + buf[start:start+2] + buf[start+4:]

    assert raw[512] == 0x0a and len(raw) == 1024
    # Change the second a from 5 to 1, retaining the different v and serial type.
    dup = replace(bytes.fromhex("04010101fd0516"), bytes.fromhex("04010101fd0116"))
    for name, data in [("reverse", swap(raw, 0)), ("duplicate", dup), ("separated", swap(dup, 1))]:
        db = folder / name
        db.write_bytes(data)
        assert sql(db, "pragma quick_check; pragma integrity_check") == [
            "ok", "row not in PRIMARY KEY order for t"]
    null = folder / "null-key"
    null.write_bytes(replace(bytes.fromhex("04010901fd21"), bytes.fromhex("04010001fd21")))
    assert sql(null, "pragma quick_check; pragma integrity_check") == ["NULL value in t.a"] * 2

    (folder / "family").write_bytes(raw[:512] + (folder / "alias").read_bytes()[512:])
    (folder / "root").write_bytes(replace(b"tablett\x02CREATE", b"tablett\x03CREATE"))
    (folder / "owner").write_bytes(replace(b"tablett\x02CREATE", b"tabletu\x02CREATE"))
    before = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)
    assert all(p.read_bytes() == b for p, b in before.items())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
