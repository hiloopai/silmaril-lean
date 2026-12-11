"""Bind fresh witnesses on both files and compare with pinned SQLite VACUUM."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

shell = sys.argv[1]


def sql(db, *args):
    return subprocess.check_output([shell, "-batch", "-bail", "-init", "/dev/null", db, *args])


assert sql(":memory:", "select sqlite_source_id()").strip().endswith(
    b"555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")


def dense_rowids(folder):
    """Dense signed ranks, including duplicates and a shadowed rowid name."""
    config = "pragma journal_mode=delete; pragma auto_vacuum=none; pragma page_size=512;"
    table = 'CREATE TABLE "t"("v" INT) STRICT;'
    index = 'CREATE INDEX "tv" ON "t"("v");'
    alias = 'CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "v" INT) STRICT;'
    insert = "insert into t(rowid,v) values"
    trio = insert + "(17,NULL),(-9,7),(0,7);"
    dense = insert + "(3,NULL),(1,7),(2,7);"
    cases = {
        "one": table + insert + "(-9,7);",
        "duplicates": table + trio,
        "shadow": 'CREATE TABLE "t"("rowid" INT) STRICT; insert into t(_rowid_,rowid) values(-9,44);',
        "empty": table,
        "alias": alias + trio,
        "indexed": table + index + trio,
        "gap": "create table scratch(x);" + table + trio + "drop table scratch;",
    }
    for name, setup in cases.items():
        src, dst = folder / name, folder / (name + "-stock")
        sql(src, config + setup)
        dst.write_bytes(src.read_bytes())
        sql(dst, "vacuum")
        col = "rowid" if name == "shadow" else "v"
        read = f"select *,typeof({col}) from t not indexed order by _rowid_"
        assert sql(src, read) == sql(dst, read)
        keys = "select _rowid_,oid from t order by _rowid_"
        if name in ("one", "duplicates", "shadow"):
            assert sql(src, keys) != sql(dst, keys)
            assert sql(src, "select count(*) from t where _rowid_=-9") == b"1\n"
            assert sql(dst, "select count(*) from t where _rowid_=-9") == b"0\n"
        elif name in ("alias", "indexed", "empty"):
            assert sql(src, keys) == sql(dst, keys)
        if name == "indexed":
            forced = "select v,rowid from t indexed by tv order by v,rowid"
            assert sql(src, forced) == sql(dst, forced) == b"|17\n7|-9\n7|0\n"

    into = str(folder / "one-into").replace("'", "''")
    sql(folder / "one", f"vacuum into '{into}'")
    assert sql(folder / "one-into", "select rowid,v from t") == b"-9|7\n"
    # All six edits have the same transition headers as the stock results.
    for name, statements in {
        "value-edit": table + insert + "(-9,8); vacuum;",
        "sparse-edit": table + "vacuum;" + insert + "(42,7);",
        "reordered": table + insert + "(17,7),(-9,NULL),(0,7); vacuum;",
        "dropped": table + insert + "(17,NULL),(-9,7); vacuum;",
        "alias-edit": alias + dense + "vacuum;",
        "index-edit": table + index + dense + "vacuum;",
        "extra": cases["one"] + 'CREATE TABLE "u"("x" INT) STRICT; vacuum;',
        "spelling": "CREATE TABLE t(v INT) STRICT;" + insert + "(-9,7); vacuum;",
        "auto": cases["one"] + "pragma auto_vacuum=incremental; vacuum;",
        "resized": cases["one"] + "pragma page_size=1024; vacuum;",
    }.items():
        sql(folder / name, config + statements)
    for db in folder.iterdir():
        assert sql(db, "pragma integrity_check") == b"ok\n", db.name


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
    dense_rowids(folder)
    if os.environ.get("VACUUM_LOGICAL") == "1":
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                        "--run", Path(__file__).with_name("LogicalSmoke.lean"), folder, "dense"], check=True)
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
