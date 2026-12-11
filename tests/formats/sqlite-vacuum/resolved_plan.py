"""Bind fresh witnesses on both files and compare with pinned SQLite VACUUM."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

shell = sys.argv[1]


def catalog_rowids(folder):
    """Keep user keys fixed while stock VACUUM closes a catalog gap."""
    config = "pragma journal_mode=delete; pragma page_size=512; pragma auto_vacuum=none;"
    s = 'CREATE TABLE "s"("v" INT) STRICT;'
    t = 'CREATE TABLE "t"("v" INT) STRICT;'
    u = 'CREATE TABLE "u"("v" INT) STRICT;'
    tv = 'CREATE INDEX "tv" ON "t"("v");'
    drop = "drop table s;"
    single = "insert into t(rowid,v) values(1,7);"
    trio = "insert into t(rowid,v) values(17,NULL),(-9,7),(0,7);"
    one = s + t + drop + single
    indexed = s + t + tv + drop + trio
    cases = {
        "one": one, "indexed": indexed, "interior-gap": t + s + tv + drop + trio,
        "user-rank": one.replace("(1,7)", "(-9,7)"), "resize": one,
        "two-gaps": s + u + t + drop + "drop table u;" + single,
        "no-gap": t + single, "interleaved": t + tv + u + trio + "insert into u values(8);",
    }
    for name, setup in cases.items():
        src, dst = folder / ("catalog-" + name), folder / ("catalog-" + name + "-stock")
        sql(src, config + setup)
        dst.write_bytes(src.read_bytes())
        sql(dst, ("pragma page_size=1024;" if name == "resize" else "") + "vacuum main")
        if name in ("one", "indexed", "interior-gap"):
            read = "select rowid,typeof(v),v from t not indexed order by rowid"
            assert sql(src, read) == sql(dst, read)
            if name != "one":
                forced = "select v,rowid from t indexed by tv order by v,rowid"
                assert sql(src, forced) == sql(dst, forced) == b"|17\n7|-9\n7|0\n"
    for name, setup in {
        "rekey": indexed.replace("(-9,7)", "(-8,7)"),
        "value": indexed.replace("(-9,7)", "(-9,8)"),
        "unique": s + t + tv.replace("CREATE INDEX", "CREATE UNIQUE INDEX") + drop + single,
        "mapped": one + "pragma auto_vacuum=incremental;",
    }.items():
        sql(folder / ("catalog-" + name), config + setup + "vacuum main")


def check_catalog_rowids(folder):
    for db in folder.glob("catalog-*"):
        assert sql(db, "pragma integrity_check") == b"ok\n", db.name
    lookup = "select type,name from sqlite_schema where rowid=2"
    assert sql(folder / "catalog-one", lookup) == sql(folder / "catalog-indexed", lookup) == b"table|t\n"
    assert sql(folder / "catalog-indexed-stock", lookup) == b"index|tv\n"
    assert sql(folder / "catalog-one-stock", lookup) == sql(folder / "catalog-partial", lookup) == b""
    assert sql(folder / "catalog-interior-gap", lookup) == b""
    assert sql(folder / "catalog-interior-gap-stock", lookup) == b"index|tv\n"
    metadata = "select * from sqlite_schema order by name; pragma index_list(t); pragma index_xinfo(tv)"
    assert sql(folder / "catalog-indexed-stock", metadata) == sql(folder / "catalog-partial", metadata)


def sql(db, *args):
    return subprocess.check_output([shell, "-batch", "-bail", "-init", "/dev/null", db, *args])


assert sql(":memory:", "select sqlite_source_id()").strip().endswith(
    b"555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
terms = ', '.join(['"v"'] * 14)
ddl = f"""
    create table scratch(x);
    CREATE TABLE "t"("v" INT, "id" INTEGER PRIMARY KEY, "w" INTEGER, "note" BLOB) STRICT;
    CREATE INDEX "tv" ON "t"({terms});
    with recursive r(i) as (values(-55) union all select i+1 from r where i<54)
    insert into t select 100000000000000000+i,i,i,
      case i when -3 then zeroblob(1536) when 0 then X'ABCD' end from r;
    drop table scratch;
"""
observation = """
    pragma page_size; pragma auto_vacuum;
    select type,name,tbl_name,sql from sqlite_schema order by name;
    select id,typeof(v),v,typeof(w),w,typeof(note),hex(note) from t not indexed order by id;
    select v,id from t indexed by tv order by v,id;
"""
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    for name, mode, setup in [
        ("ordinary", "NONE", ddl),
        ("mapped", "INCREMENTAL", ddl),
        ("different", "NONE", ddl.replace("ABCD", "ABCE")),
        ("explicit-asc", "NONE", ddl.replace('ON "t"("v",', 'ON "t"("v" ASC,')),
        ("stale-index", "NONE", ddl.replace('ON "t"("v",', 'ON "t"("w",')),
        # No catalog rowid gap. Stock VACUUM can renumber catalog rows,
        # which is outside the stronger preservation relation used here.
        ("stock", "INCREMENTAL", ddl.replace("create table scratch(x);", "").replace("drop table scratch;", "")),
    ]:
        sql(folder / name, f"pragma page_size=512; pragma auto_vacuum={mode};" + setup)
    catalog_rowids(folder)
    stale = folder / "stale-index"
    sql(stale, ".dbconfig defensive off", """pragma writable_schema=on;
        update sqlite_schema set sql=replace(sql,'ON "t"("w",','ON "t"("v",') where name='tv';""")
    assert sql(stale, "pragma quick_check") == b"ok\n"
    assert b"missing from index tv" in sql(stale, "pragma integrity_check")
    stock, stock_after = folder / "stock", folder / "stock-after"
    stock_after.write_bytes(stock.read_bytes())
    sql(stock_after, "vacuum")
    assert sql(stock, observation) == sql(stock_after, observation)
    for db in (stock, stock_after, folder / "explicit-asc", folder / "different"):
        assert sql(db, "pragma integrity_check") == b"ok\n"
    plain, plain_stock, plain_out = (folder / p for p in ("plain", "plain-stock", "plain-out"))
    sql(plain, """CREATE TABLE "u"("x" ANY) STRICT;
                  insert into u(rowid,x) values(-9,7),(0,7),(2,NULL),(17,char(65,0,66)),(28,X'410042')""")
    plain_stock.write_bytes(plain.read_bytes())
    sql(plain_stock, "vacuum")
    inputs = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("ResolvedPlan.lean"), shell, tmp], check=True)
    assert all(p.read_bytes() == image for p, image in inputs.items())
    for path in (plain, plain_out, plain_stock):
        assert sql(path, "pragma integrity_check") == b"ok\n"
    check_catalog_rowids(folder)
    content = """select type,name,tbl_name,sql from sqlite_schema order by name;
                 select typeof(x),hex(x) from u order by 1,2"""
    identity = "select rowid,typeof(x),hex(x) from u order by rowid"
    assert sql(plain, content) == sql(plain_out, content) == sql(plain_stock, content)
    assert sql(plain, identity) == sql(plain_out, identity) != sql(plain_stock, identity)
    for name in ("ordinary", "mapped"):
        src, out = folder / name, folder / (name + "-out")
        ref = folder / (name + "-stock")
        ref.write_bytes(inputs[src])
        sql(ref, "vacuum")
        for path in (src, out, ref):
            assert sql(path, "pragma integrity_check") == b"ok\n"
        assert sql(src, observation) == sql(out, observation) == sql(ref, observation)
        assert sql(out, "pragma schema_version") == sql(ref, "pragma schema_version")
        assert sql(out, "pragma freelist_count") == b"0\n"
        roots = "select rootpage from sqlite_schema where name='tv'"
        assert sql(src, roots) != sql(out, roots)
        if name == "mapped":
            assert sql(out, "pragma auto_vacuum") == b"2\n" and int(sql(out, "pragma page_count")) > 105
    print("independently resolved ordinary and mapped rollback candidates passed")
