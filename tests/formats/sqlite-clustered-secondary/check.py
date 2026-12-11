"""Exercise the opt-in two-tree binder on temporary stock SQLite files."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
TABLE = 'CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID'
AB = 'CREATE INDEX "i" ON "t"("a", "b")'
VA = 'CREATE INDEX "i" ON "t"("v", "a")'
INSERT = 'INSERT INTO t VALUES(5,22,-3),(-2,11,7),(1,NULL,-3),(5,22,4)'
PINS = {
    "ab": "fa6ca7dac5fa6f6182601e79799a317519aa4274a8858630aebab3f8e8078d1d",
    "va": "410681ec805ef3b3c598c25ff54c6850e308cbf3eb1104feb0baacb1b2ad1f6d",
    "moved": "316c863975e1d84fe712ea54e0880273c24c573f42b98252a9a90fd2c0bc6552",
}


def check(shell, folder):
    def sql(name, statement, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output(
            [shell, "-batch", "-init", "/dev/null", "-bail", *flags, folder / name, statement],
            text=True).splitlines()

    def create(name, index, table=TABLE):
        sql(name, f"pragma page_size=512; pragma auto_vacuum=none; {table}; {index}; {INSERT}", True)

    create("ab", AB)
    create("va", VA)
    assert sql("ab", "select sqlite_source_id()") == [SOURCE_ID]
    va = (folder / "va").read_bytes()
    (folder / "moved").write_bytes(va)
    sql("moved", "pragma auto_vacuum=incremental; vacuum", True)
    for name, root, ddl in [("ab", 2, AB), ("va", 2, VA), ("moved", 3, VA)]:
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == PINS[name]
        assert sql(name, "select type,name,tbl_name,rootpage,sql from sqlite_schema order by rowid") == [
            f"table|t|t|{root}|{TABLE}", f"index|i|t|{root+1}|{ddl}"]
        assert sql(name, "pragma index_xinfo(t)") == [
            "0|2|b|0|BINARY|1", "1|0|a|0|BINARY|1", "2|1|v|0|BINARY|0"]
        assert sql(name, "pragma index_xinfo(i)") == (
            ["0|0|a|0|BINARY|1", "1|2|b|0|BINARY|1"] if ddl == AB else
            ["0|1|v|0|BINARY|1", "1|0|a|0|BINARY|1", "2|2|b|0|BINARY|0"])
        assert sql(name, "pragma integrity_check") == ["ok"]

    create("renamed", VA.replace('"a"', '"other"').replace('"i"', '"ix"'), TABLE.replace('"a"', '"other"'))
    create("singleton", "")
    create("extra", VA + '; CREATE INDEX "j" ON "t"("b")')
    create("owner-key", VA, TABLE.replace('KEY("b", "a")', 'KEY("a", "b")'))
    create("desc", VA.replace('"v"', '"v" DESC'))
    create("collation", VA.replace('"a"', '"a" COLLATE NOCASE'))
    create("partial", VA + " WHERE v IS NOT NULL")
    create("reordered", VA.replace('"v", "a"', '"a", "v"'))

    def edit(name, old, new):
        assert len(old) == len(new) and va.count(old) == 1
        (folder / name).write_bytes(va.replace(old, new))

    edit("owner", b"indexit\x03CREATE", b"indexiu\x03CREATE")
    edit("root", b"indexit\x03CREATE", b"indexit\x04CREATE")
    edit("shared", b"indexit\x03CREATE", b"indexit\x02CREATE")
    assert len(va) == 1536 and va[512] == va[1024] == 0x0a
    table_leaf = bytes.fromhex("0d00000000020000") + bytes(504)
    (folder / "table-family").write_bytes(va[:512] + table_leaf + va[1024:])
    (folder / "index-family").write_bytes(va[:1024] + table_leaf)

    # Replace the last secondary record (22,5,4), preserving widths and order.
    old = bytes.fromhex("04010101160504")
    edit("orphan", old, bytes.fromhex("04010101160506"))
    edit("stale", old, bytes.fromhex("04010101170504"))
    for name in ["orphan", "stale"]:
        assert sql(name, "pragma quick_check; pragma integrity_check") == ["ok", "row 3 missing from index i"]
    (folder / "short").write_bytes(va[:1024] + (folder / "ab").read_bytes()[1024:])

    before = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)
    assert all(p.read_bytes() == data for p, data in before.items())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
