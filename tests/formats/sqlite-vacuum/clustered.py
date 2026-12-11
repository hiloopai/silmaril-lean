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
    "one": "cdfd48ff9195169487486c291acd308620d8e54a5eb27f0881e5945ed4c9a8fb",
    "one-stock": "26edd99b505e236303bb1fb84519c1da297ecd5df70a731d24469ce3f0bacec7",
    "one-native": "26edd99b505e236303bb1fb84519c1da297ecd5df70a731d24469ce3f0bacec7",
    "thin": "b402f9b730bc14a409a7fc1d67b2118926103fc1bef344e70ce5f8b15c4cdbb1",
    "thin-stock": "808e9d4e5844221604f6e53dcc5bb9f1c68b7d506b7a5f9dd1fcff6bf89d5b7d",
    "thin-native": "70486baae6780f1c55ebe1090e16851b656be62c73142b932ee0de5c76ba64d8",
    "native": "04758e7558d54642d9c4572a62ae39c7aaaecf3b6f0c026d1c1e06803f6242e6",
    "source": "5a1874ea88536ec9f9078d57a2d7d4a41a4daae8469ec29ba47c5811dc9b5b29",
    "mapped": "fb7698c635c58c50b3b5e827c9671e9b51d76366c6441ca9d091ee98cb8c4835",
    "size": "056eae397db4d8ea2b1a2499b073760ede81920eae0cdb25a51a222dfcefe08f",
    "resize-native": "8e923927c47c452fc6086ae405f32cbdf7a2bb8830bcd7787d10556a532ba778",
    "into-stock": "43e6e730b4d11e1f843f44cc777aa8bef9245269d1625f01205178ffdd8846f8",
    "into-native": "4ad8af3f6708edc57ca95ab2d63f18e758edf47c63d48bc6592a525bbe890f4f",
    "edit": "a45509af2c3a179c8b06392ed86384aa3305b3b0f10bd569f801b8ebccf9f3cf",
}


def detached(folder, sql, raw):
    # Observe the original file on the same connection on both sides of INTO.
    state = "pragma page_size; pragma auto_vacuum; pragma journal_mode;"
    target = folder / "into-stock"
    assert not target.exists()
    dest = str(target).replace("'", "''")
    result = sql("source", "pragma auto_vacuum=incremental; pragma page_size=1024;" + state +
                 "select writefile(file||'.start', readfile(file)) from pragma_database_list where name='main';"
                 + f"vacuum main into '{dest}';" + state, True)
    assert result.splitlines() == ["512", "0", "delete", str(len(raw)), "512", "0", "delete"]
    assert raw == (folder / "source.start").read_bytes() == (folder / "source").read_bytes()
    # Change only the source writer marker. A fresh commit stamps the pinned version.
    early = raw[:99] + bytes([raw[99]-1]) + raw[100:]
    (folder / "into-early").write_bytes(early)
    sql("into-early", f"pragma auto_vacuum=incremental; pragma page_size=1024; vacuum into '{dest}-early';", True)
    assert (folder / "into-early").read_bytes() == early
    assert (folder / "into-stock-early").read_bytes() == target.read_bytes()
    for into, inplace in [("into-stock", "size"), ("into-native", "resize-native")]:
        a, b = [(folder / n).read_bytes() for n in (into, inplace)]
        assert len(a) == len(b) == 15 * 1024
        assert sql(into, state) == "1024\n2\ndelete\n"
        assert sql(into, "select rowid,* from sqlite_schema") == sql(inplace, "select rowid,* from sqlite_schema")
        assert a[18:21] == bytes([1, 1, 0])
        assert [int.from_bytes(a[j:j+4], "big") for j in (24, 40, 52, 92, 96)] == [1, 4, 3, 1, 3054001]
        assert [(j, x, y) for j, (x, y) in enumerate(zip(a, b)) if x != y] == [(27, 1, 6), (95, 1, 6)]
    data = (folder / "into-native").read_bytes()
    for name, offset, val in [("into-edit", 2803, 41), ("into-version", 99, data[99]-1), ("into-parent", 1033, 2)]:
        (folder / name).write_bytes(data[:offset] + bytes([val]) + data[offset+1:])
    checks = "pragma quick_check; pragma integrity_check"
    for name in ("into-edit", "into-version"):
        assert sql(name, checks) == "ok\nok\n"
    assert sql("into-parent", checks).count("expected=(5,3) got=(5,2)") == 2


def check(shell, folder, all_sizes=False):
    def sql(name, query, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output(
            [shell, "-batch", "-bail", "-init", "/dev/null", *flags, folder / name, query], text=True)

    def run_lean(driver, sizes):
        before = {p: p.read_bytes() for p in folder.iterdir()}
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                        "--run", Path(__file__).with_name(driver), folder, *sizes], check=True)
        assert all(p.read_bytes() == data for p, data in before.items())

    init = "pragma page_size=512; pragma auto_vacuum=none; pragma journal_mode=delete;"
    sql("source", init + DDL + ROWS, True)
    assert sql("source", "select sqlite_source_id()").strip().endswith(
        "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
    raw = (folder / "source").read_bytes()
    # Generate with Lean before any stock VACUUM output exists.
    run_lean("Detached.lean", ["prepare"])
    run_lean("Resize.lean", ["prepare"])
    (folder / "thin").write_bytes(raw)
    sql("thin", "delete from t where a>0", True)
    sql("one", init + DDL + "insert into t values(0,5,1)", True)
    sizes = [str(1 << i) for i in range(10, 17)] if all_sizes else ["1024"]
    for name in sizes:
        sql(name, f"pragma page_size={name};pragma auto_vacuum=none;" + DDL + ROWS, True)

    # Isolate the signed key, physical root and reserve in independent sources.
    kb = "pragma page_size=1024;pragma auto_vacuum=none;"
    sql("altkey", kb + "create view w as select 0;" + DDL + "drop view w;" + ROWS, True)
    sql("altroot", kb + "create table p(x);create table q(x);drop table p;drop table q;" + DDL + ROWS, True)
    roots = "select rowid,rootpage from sqlite_schema"
    assert sql("altkey", roots) == "2|2\n" and sql("altroot", roots) == "1|3\n"
    subprocess.run([shell, "-batch", "-bail", "-init", "/dev/null", folder / "reserve"],
                   input=kb + "\n.filectrl reserve_bytes 8\n" + DDL + ROWS,
                   text=True, capture_output=True, check=True)
    assert (folder / "reserve").read_bytes()[20] == 8
    # Point the catalog at the rightmost leaf, stranding the rest of the tree.
    tree = bytearray((folder / "altroot").read_bytes())
    assert tree[931] == 3 and int.from_bytes(tree[2056:2060], "big") == 14
    tree[931] = 14
    (folder / "redirected").write_bytes(tree)
    assert "Page 3: never used" in sql("redirected", "pragma integrity_check")
    run_lean("PrepareClustered.lean", sizes)
    pairs = [("source", "mapped", "native"), ("thin", "thin-stock", "thin-native"),
             ("one", "one-stock", "one-native")]
    pairs.extend((n, n + "-stock", n + "-native") for n in [*sizes, "altroot", "altkey"])
    requests = [(src, stock, "pragma auto_vacuum=incremental;") for src, stock, _ in pairs]
    requests += [("source", "mode", "pragma auto_vacuum=full;"),
                 ("source", "size", "pragma auto_vacuum=incremental; pragma page_size=1024;")]
    requests += [("source", f"resize-{n}", f"pragma auto_vacuum=incremental; pragma page_size={n};")
                 for n in [1000, 2048]]
    state = "pragma page_size; pragma auto_vacuum; pragma journal_mode;"
    for src, name, pragma in requests:
        preimage = (folder / src).read_bytes()
        (folder / name).write_bytes(preimage)
        actual = sql(name, pragma + state + """select writefile(file||'.start', readfile(file))
            from pragma_database_list where name='main'; vacuum main;""" + state, True)
        if name in ["mapped", "size", "resize-1000", "resize-2048"]:
            size = {"size": 1024, "resize-2048": 2048}.get(name, 512)
            assert actual.splitlines() == ["512", "0", "delete", str(len(preimage)), str(size), "2", "delete"]
        assert (folder / (name + ".start")).read_bytes() == preimage
    assert sql("mode", "pragma auto_vacuum") == "1\n"
    assert sql("size", "pragma page_size") == "1024\n"

    # Invalid SQL size is ignored in this stock run. Pure resize requires a legal request.
    assert (folder / "resize-1000").read_bytes() == (folder / "mapped").read_bytes()
    pairs.append(("source", "size", "resize-native"))
    resized = (folder / "resize-native").read_bytes()
    assert resized[1024:1034].hex() == "01000000000500000003"  # Root 3 and child 4
    assert resized[2048] == 2 and resized[2802:2804].hex() == "1028"
    for name, offset, value in [("resize-parent", 1033, 2), ("resize-edit", 2803, 41)]:
        (folder / name).write_bytes(resized[:offset] + bytes([value]) + resized[offset+1:])
    # A mapped image with incremental flag zero is FULL.
    (folder / "resize-full").write_bytes(resized[:64] + bytes(4) + resized[68:])
    assert sql("resize-full", "pragma auto_vacuum") == "1\n"
    (folder / "resize-tail").write_bytes(resized + bytes(512))
    wrong = bytearray(resized)
    wrong[24:28] = wrong[92:96] = raw[24:28]
    (folder / "resize-counter").write_bytes(wrong)
    for n in ["source", "size", "resize-native"]:
        data = (folder / n).read_bytes()
        assert data[18:21] == bytes([1, 1, 0])
        root = 2 if n == "source" else 3
        assert sql(n, roots) == f"1|{root}\n"
        assert sql(n, state + "pragma page_count;") == (
            "512\n0\ndelete\n33\n" if root == 2 else "1024\n2\ndelete\n15\n")
    run_lean("Resize.lean", ["replay"])
    detached(folder, sql, raw)
    pairs.append(("source", "into-stock", "into-native"))
    run_lean("Detached.lean", ["replay"])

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
    one = (folder / "one").read_bytes()
    assert one[-6:].hex() == "050409080105"
    (folder / "null").write_bytes(one[:-3] + b"\0" + one[-2:])

    # Swap the right children of root 3 and branch 28. Repair their map
    # entries: every page remains reachable once, but leaf depths differ.
    depth = bytearray((folder / "native").read_bytes())
    root, branch = 2 * 512 + 11, 27 * 512 + 11
    assert (depth[root], depth[branch]) == (29, 20)
    child = bytearray(depth)
    child[root] = 28
    (folder / "child").write_bytes(child)
    depth[root], depth[branch] = 20, 29
    depth[512 + 5 * (20 - 3) + 4] = 3
    depth[512 + 5 * (29 - 3) + 4] = 28
    (folder / "depth").write_bytes(depth)
    assert "Child page depth differs" in sql("depth", "pragma integrity_check")
    assert "2nd reference to page 28" in sql("child", "pragma integrity_check")

    # First interior record of the two-level Lean output. Change only v.
    thin = bytearray((folder / "thin-native").read_bytes())
    assert thin[1024] == 2 and thin[1266:1268] == bytes.fromhex("1026")
    thin[1267] += 1
    (folder / "thin-edit").write_bytes(thin)

    # Damage the map or only the first interior payload of the 1 KiB Lean output.
    larger = (folder / "1024-native").read_bytes()
    assert larger[1024] == 1 and larger[2048] == 2 and larger[2802:2804].hex() == "1028"
    (folder / "1024-map").write_bytes(larger[:1024] + b"\x02" + larger[1025:])
    (folder / "1024-edit").write_bytes(larger[:2803] + b"\x29" + larger[2804:])
    assert "Bad ptr map entry" in sql("1024-map", "pragma integrity_check")

    # Three independently clean edits of the rewritten target.
    rebuilt = (folder / "altkey-native").read_bytes()
    assert rebuilt[915:917] == b"k\x01" and rebuilt[2802:2804].hex() == "1028"
    (folder / "kept").write_bytes(rebuilt[:916] + b"\x02" + rebuilt[917:])
    (folder / "altkey-edit").write_bytes(rebuilt[:2803] + b"\x29" + rebuilt[2804:])
    old = b'tablett\x03CREATE TABLE "t"'
    assert rebuilt.count(old) == 1
    (folder / "owner").write_bytes(rebuilt.replace(old, b'tableuu\x03CREATE TABLE "u"'))
    assert sql("owner", "select name,tbl_name from sqlite_schema") == "u|u\n"

    for name, pin in PINS.items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == pin
    checks = "pragma quick_check; pragma integrity_check"
    for name in ("edit", "thin-edit", "1024-edit", "counter", "mode", "size", "kept", "altkey-edit", "owner", "reserve"):
        assert sql(name, checks) == "ok\nok\n"
    for name in ("resize-2048", "resize-edit", "resize-counter", "resize-tail", "resize-full"):
        assert sql(name, checks) == "ok\nok\n"
    assert sql("resize-parent", checks).count("expected=(5,3) got=(5,2)") == 2
    for name in ("order", "duplicate"):
        assert sql(name, checks) == "ok\nrow not in PRIMARY KEY order for t\n"
    assert sql("null", checks) == "NULL value in t.a\n" * 2
    assert "Bad ptr map entry" in sql("map", checks)
    assert "freelist" in sql("free", checks).lower()
    query = "select a,coalesce(v,'NULL'),b from t order by b,a"
    observed = sql("source", query)
    assert observed == sql("mapped", query)
    assert sql("edit", query) == observed.replace("|4473|", "|4472|") != observed
    assert sql("resize-edit", query) == observed.replace("|4136|", "|4137|") != observed
    assert sql("into-edit", query) == observed.replace("|4136|", "|4137|") != observed
    slim = sql("thin", query)
    assert sql("thin-edit", query) == slim.replace("|4134|", "|4135|") != slim
    (folder / "rows").write_text(observed)
    assert sql("1024-edit", query) == observed.replace("|4136|", "|4137|") != observed
    run_lean("Clustered.lean", sizes)

    typed = "select typeof(a),quote(a),typeof(v),quote(v),typeof(b),quote(b) from t order by b,a"
    metadata = """pragma page_size; pragma auto_vacuum; pragma freelist_count;
        pragma schema_version; select rowid,* from sqlite_schema order by rowid"""
    for src, stock, native in pairs:
        for name in (src, stock, native):
            assert sql(name, checks) == "ok\nok\n"
        assert sql(src, typed) == sql(native, typed) == sql(stock, typed)
        assert sql(native, metadata) == sql(stock, metadata)
    lookup = """select rowid,_rowid_,oid,name,rootpage from main.sqlite_schema;
        select exists(select 1 from sqlite_schema where rowid=1),
               exists(select 1 from sqlite_schema where rowid=2)"""
    for n, k, r in [("1024", 1, 2), ("altroot", 1, 3), ("altkey", 2, 2)]:
        assert sql(n, lookup) == f"{k}|{k}|{k}|t|{r}\n{2-k}|{k-1}\n"
        assert sql(n+"-stock", lookup) == sql(n+"-native", lookup) == "1|1|1|t|3\n1|0\n"
    assert sql("kept", lookup) == "2|2|2|t|3\n0|1\n"
    assert sql("native", "pragma page_count") == "29\n"
    assert sql("mapped", "pragma page_count") == "28\n"
    assert "Bad ptr map entry key=4 expected=(5,28) got=(5,3)" in sql("parent", "pragma integrity_check")
    print("SQLite full checks, typed rows and relocated catalog agree for Lean and stock")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp), all_sizes="--all-sizes" in sys.argv[2:])
