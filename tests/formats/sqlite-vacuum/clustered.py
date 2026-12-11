"""Generate and replay clustered VACUUM images in a scratch directory."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

DDL = 'CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID;'
ROWS = """
WITH RECURSIVE n(i) AS (VALUES(0) UNION ALL SELECT i+1 FROM n WHERE i<479)
INSERT INTO t(a,v,b)
SELECT CASE WHEN i%2=0 THEN -9223372036854775808 ELSE 9223372036854775807 END,
       CASE WHEN i%7<>0 THEN 4096+i END,
       CASE WHEN i<240 THEN -9223372036854775808+i/2 ELSE 9223372036854775807-(239-i/2) END
  FROM n ORDER BY (i*73)%480;
CREATE TABLE scratch(x);
INSERT INTO scratch VALUES(zeroblob(1500));
DROP TABLE scratch;
"""
PINS = {
    "native": "04758e7558d54642d9c4572a62ae39c7aaaecf3b6f0c026d1c1e06803f6242e6",
    "source": "5a1874ea88536ec9f9078d57a2d7d4a41a4daae8469ec29ba47c5811dc9b5b29",
    "mapped": "fb7698c635c58c50b3b5e827c9671e9b51d76366c6441ca9d091ee98cb8c4835",
    "edit": "a45509af2c3a179c8b06392ed86384aa3305b3b0f10bd569f801b8ebccf9f3cf",
}


def check(shell, folder):
    def sql(name, query, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output(
            [shell, "-batch", "-bail", "-init", "/dev/null", *flags, folder / name, query], text=True)

    def run_lean(driver):
        before = {p: p.read_bytes() for p in folder.iterdir()}
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                        "--run", Path(__file__).with_name(driver), folder], check=True)
        assert all(p.read_bytes() == data for p, data in before.items())

    init = "pragma page_size=512; pragma auto_vacuum=none; pragma journal_mode=delete;"
    sql("source", init + DDL + ROWS, True)
    assert sql("source", "select sqlite_source_id()").strip().endswith(
        "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
    raw = (folder / "source").read_bytes()
    # Generate with Lean before any stock VACUUM output exists.
    (folder / "thin").write_bytes(raw)
    sql("thin", "delete from t where a>0", True)
    run_lean("PrepareClustered.lean")
    for name, pragma in [("mapped", "pragma auto_vacuum=incremental;"),
                         ("mode", "pragma auto_vacuum=full;"),
                         ("size", "pragma auto_vacuum=incremental; pragma page_size=1024;")]:
        (folder / name).write_bytes(raw)
        sql(name, pragma + """select writefile(file||'.start', readfile(file))
            from pragma_database_list where name='main'; vacuum main;""", True)
        assert (folder / (name + ".start")).read_bytes() == raw
    assert sql("mode", "pragma auto_vacuum") == "1\n"
    assert sql("size", "pragma page_size") == "1024\n"

    # Root 3, interior record 378, physical order b,a,v. Vary only one field.
    target = (folder / "mapped").read_bytes()
    assert target[1024] == 2 and target[1514:1536].hex() == "040606027fffffffffffffcc7fffffffffffffff1179"
    for name, off, data in [("edit", 1535, b"\x78"), ("order", 1518, bytes(8)),
                            ("duplicate", 1526, (1 << 63).to_bytes(8, "big")), ("map", 512, b"\x02")]:
        (folder / name).write_bytes(target[:off] + data + target[off+len(data):])
    counter = bytearray(target)
    counter[24:28] = counter[92:96] = raw[24:28]
    (folder / "counter").write_bytes(counter)
    (folder / "free").write_bytes(raw[:36] + (3).to_bytes(4, "big") + raw[40:])
    sql("one", init + DDL + "insert into t values(0,5,1)", True)
    one = (folder / "one").read_bytes()
    assert one[-6:].hex() == "050409080105"
    (folder / "null").write_bytes(one[:-3] + b"\0" + one[-2:])

    for name, pin in PINS.items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == pin
    checks = "pragma quick_check; pragma integrity_check"
    for name in (*PINS, "thin", "counter", "mode", "size"):
        assert sql(name, checks) == "ok\nok\n"
    for name in ("order", "duplicate"):
        assert sql(name, checks) == "ok\nrow not in PRIMARY KEY order for t\n"
    assert sql("null", checks) == "NULL value in t.a\n" * 2
    assert "Bad ptr map entry" in sql("map", checks)
    assert "freelist" in sql("free", checks).lower()
    query = "select a,coalesce(v,'NULL'),b from t order by b,a"
    observed = sql("source", query)
    assert observed == sql("mapped", query)
    assert sql("edit", query) == observed.replace("|4473|", "|4472|") != observed
    (folder / "rows").write_text(observed)
    run_lean("Clustered.lean")

    typed = "select typeof(a),quote(a),typeof(v),quote(v),typeof(b),quote(b) from t order by b,a"
    assert sql("source", typed) == sql("native", typed) == sql("mapped", typed)
    metadata = """pragma page_size; pragma auto_vacuum; pragma freelist_count;
        pragma schema_version; select rowid,* from sqlite_schema order by rowid"""
    assert sql("native", metadata) == sql("mapped", metadata)
    assert sql("native", "pragma page_count") == "29\n"
    assert sql("mapped", "pragma page_count") == "28\n"
    assert "Bad ptr map entry key=4 expected=(5,28) got=(5,3)" in sql("parent", "pragma integrity_check")
    print("SQLite full checks, typed rows and relocated catalog agree for Lean and stock")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
