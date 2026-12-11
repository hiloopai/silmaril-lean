"""Bounded two-root VACUUM comparison in disposable files."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE = """
PRAGMA page_size=1024;
PRAGMA auto_vacuum=NONE;
PRAGMA journal_mode=DELETE;
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID;
CREATE INDEX "ix" ON "t"("v", "a");
WITH RECURSIVE n(i) AS (VALUES(0) UNION ALL SELECT i+1 FROM n WHERE i<479)
INSERT INTO t(a,v,b)
SELECT CASE WHEN i%2=0 THEN -9223372036854775808 ELSE 9223372036854775807 END,
       CASE WHEN i%3<>0 THEN i%5-2 END,
       CASE WHEN i<240 THEN -9223372036854775808+i/2 ELSE 9223372036854775807-(239-i/2) END
  FROM n ORDER BY (i*73)%480;
CREATE TABLE scratch(x);
INSERT INTO scratch VALUES(zeroblob(1500));
DROP TABLE scratch;
"""
PINS = {
    "source": "5a9e714140810b88c2b6b2b2ae7529f581c084ae0a5bcf9ff231252420042d70",
    "stock": "f8016418f8b4cfd2cb36f5649ca4106a810cf42d7dbad7cfaaed834996b67d41",
    "native": "da410e847d9cb73c289a31867178cf3ec6a68a7179dbec719ba6e2619abe2f7b",
}


def check(shell, folder):
    def sql(name, query, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output([shell, "-batch", "-bail", "-init", "/dev/null",
                                        *flags, folder / name, query], text=True)

    def lean(phase):
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                        "--run", Path(__file__).with_name("TwoRoot.lean"), folder, phase], check=True)

    sql("source", SOURCE, True)
    assert sql("source", "select sqlite_source_id()").strip().endswith(
        "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
    source = (folder / "source").read_bytes()
    lean("prepare")
    (folder / "stock").write_bytes(source)
    sql("stock", """pragma auto_vacuum=incremental;
        select writefile(file||'.start',readfile(file)) from pragma_database_list where name='main';
        vacuum main;""", True)
    assert (folder / "stock.start").read_bytes() == source

    pk = "from t indexed by sqlite_autoindex_t_1"
    ix = "from t indexed by ix"
    typed = "select typeof(a),quote(a),typeof(v),quote(v),typeof(b),quote(b) "
    checks = "pragma quick_check; pragma integrity_check"
    catalog = "select rowid,type,name,tbl_name,rootpage,sql from main.sqlite_schema order by rowid"
    assert sql("stock", catalog) == sql("native", catalog)
    for name, pin in PINS.items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == pin
        assert sql(name, checks) == "ok\nok\n"
        r = 2 if name == "source" else 3
        assert sql(name, "select rowid,name,rootpage from sqlite_schema order by rowid") == f"1|t|{r}\n2|ix|{r+1}\n"
        assert sql(name, "pragma index_xinfo(ix)") == "0|1|v|0|BINARY|1\n1|0|a|0|BINARY|1\n2|2|b|0|BINARY|0\n"
        plan = sql(name, "explain query plan select a,v,b " + ix + " order by v,a,b")
        assert "COVERING INDEX ix" in plan and "TEMP B-TREE" not in plan
        for path, order in [(pk, "b,a"), (ix, "v,a,b")]:
            assert sql(name, typed + path + " order by " + order) == sql("source", typed + pk + " order by " + order)
    (folder / "primary").write_text(sql("source", "select a,coalesce(v,'NULL'),b " + pk + " order by b,a"))
    (folder / "secondary").write_text(sql("source", "select coalesce(v,'NULL'),a,b " + ix + " order by v,a,b"))

    raw = (folder / "native").read_bytes()

    def edit(name, patch):
        data = bytearray(raw)
        for i, v in patch.items():
            data[i] = v
        (folder / name).write_bytes(data)

    # Move a tied b suffix between secondary root 4 and leaf 17.
    edit("swap", {3840: raw[17407], 17407: raw[3840]})
    assert sql("swap", checks) == "ok\nrow 259 missing from index ix\n"
    scan = typed + ix + " order by v,a,b"
    good = sql("native", scan).splitlines()
    bad = sql("swap", scan).splitlines()
    assert good != bad and sorted(good) == sorted(bad)
    lo, hi = "9223372036854775694", "9223372036854775697"
    for key in [lo, hi]:
        pred = " where v is null and a=-9223372036854775808 and b=" + key
        for name in PINS:
            assert sql(name, "select b " + ix + pred).splitlines() == [key]
        assert sql("swap", "select b " + pk + pred).splitlines() == [key]
        assert sql("swap", "select b " + ix + pred).splitlines() == ([hi, lo] if key == lo else [])

    # Last record v=2 becomes 3 in the index, then also in the owner.
    edit("stale", {28655: 3})
    edit("clean", {28655: 3, 16383: 3})
    assert sql("stale", checks) == "ok\nrow 480 missing from index ix\n"
    last = " where b=9223372036854775807 and a=9223372036854775807"
    assert sql("stale", "select v " + pk + last) == "2\n"
    assert sql("stale", "select v " + ix + last) == "3\n"
    edit("class", {28652: 15})  # One-byte TEXT instead of integer.
    assert sql("class", checks) == "ok\nrow 480 missing from index ix\n"
    edit("roles", {880: 4, 989: 3})
    edit("parent", {1098: 3})  # Leaf 17 must point to root 4.
    edit("key", {974: 3})
    edit("counter", {27: source[27], 95: source[95]})
    for name in ["clean", "key", "counter"]:
        assert sql(name, checks) == "ok\nok\n"
    for pragma in ["pragma quick_check(1)", "pragma integrity_check(1)"]:
        assert "expected=(5,4) got=(5,3)" in sql("parent", pragma)
        assert "NULL value in t.b" in sql("roles", pragma)
    data = bytearray(source)
    data[23560:23564] = source[23562:23564] + source[23560:23562]  # Owner leaf 24.
    (folder / "primary-order").write_bytes(data)
    assert sql("primary-order", checks) == "ok\nrow not in PRIMARY KEY order for t\n"
    lean("replay")
    if os.environ.get("VACUUM_LOGICAL") == "1":
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                        "--run", Path(__file__).with_name("LogicalSmoke.lean"), folder, "cluster"], check=True)
    assert (folder / "source").read_bytes() == source


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
