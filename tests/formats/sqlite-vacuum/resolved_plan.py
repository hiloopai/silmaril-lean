"""Bind fresh witnesses on both files and compare with pinned SQLite VACUUM."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

shell = sys.argv[1]


def sql(db, *args):
    return subprocess.check_output([shell, "-batch", "-bail", "-init", "/dev/null", db, *args])


def pragma_preimages(folder):
    def counter(path):
        return int.from_bytes(path.read_bytes()[24:28], "big")

    for i in range(3):
        src = folder / f"mode-{i}"
        sql(src, f"""pragma journal_mode=delete; pragma page_size=512; pragma auto_vacuum={i};
            CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "v" INT) STRICT;
            CREATE INDEX "tv" ON "t"("v");
            insert into t values(-8,NULL),(7,99);""")
        assert int(sql(src, "pragma auto_vacuum")) == i
        assert sql(src, "pragma integrity_check") == b"ok\n"
        for j in range(3):
            dst = folder / f"mode-{i}-{j}"
            start = folder / f"mode-{i}-{j}-start"
            dst.write_bytes(src.read_bytes())
            # One connection so pending settings survive. Only this shell
            # has access to the scratch file. Bind after the shell exits.
            sql(dst, f"""pragma auto_vacuum={j};
                select writefile(file || '-start',readfile(file))
                  from pragma_database_list where name='main';
                vacuum;""")
            assert counter(start) == counter(src) + int(i != 0 and j != 0), (i, j)
            assert counter(dst) == counter(start) + 1, (i, j)
            assert int(sql(start, "pragma auto_vacuum")) == (j if i and j else i)
            assert int(sql(dst, "pragma auto_vacuum")) == j
            for path in (start, dst):
                assert sql(path, "pragma integrity_check") == b"ok\n"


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
no_gap = ddl.replace("create table scratch(x);", "").replace("drop table scratch;", "")
records = """
    select type,name,tbl_name,sql from sqlite_schema order by name;
    select id,typeof(v),v,typeof(w),w,typeof(note),hex(note) from t not indexed order by id;
    select v,id from t indexed by tv order by v,id;
"""
roots = "select rootpage from sqlite_schema where name='tv'"
observation = "pragma page_size; pragma auto_vacuum;" + records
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
        ("stock", "INCREMENTAL", no_gap),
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
    small = no_gap.replace("values(-55)", "values(-8)").replace("i<54", "i<7")
    for name, reserve in (("wide", 16), ("reserve", 64)):
        sql(folder / name, "pragma page_size=4096;", f".filectrl reserve_bytes {reserve}",
            "pragma auto_vacuum=NONE;" + small)
        assert (folder / name).read_bytes()[20] == reserve
    sql(folder / "wide", 'CREATE UNIQUE INDEX "tw" ON "t"("w", "id")')
    targets = [("stock", 0, 65536, 65536), ("wide", 2, 512, 512), ("reserve", 1, 512, 1024)]
    for name, mode, size, _ in targets:
        ref = folder / (name + "-target")
        ref.write_bytes((folder / name).read_bytes())
        sql(ref, f"pragma page_size={size}; pragma auto_vacuum={mode}; vacuum")
    pragma_preimages(folder)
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
        assert sql(src, roots) != sql(out, roots)
        if name == "mapped":
            assert sql(out, "pragma auto_vacuum") == b"2\n" and int(sql(out, "pragma page_count")) > 105
    print("independently resolved ordinary and mapped rollback candidates passed")
    for name, mode, _, actual in targets:
        src = folder / name
        ref, out = folder / (name + "-target"), folder / (name + "-resized")
        for path in (src, out, ref):
            assert sql(path, "pragma integrity_check") == b"ok\n"
        for path in (out, ref):
            assert sql(path, "pragma freelist_count") == b"0\n"
            assert int(sql(path, "pragma page_size")) == actual
            assert int(sql(path, "pragma auto_vacuum")) == mode
            assert path.read_bytes()[20] == inputs[src][20]
            assert sql(path, roots) != sql(src, roots)
        reads = records
        if name == "wide":
            reads += "select w,id from t indexed by tw order by w,id;"
        assert sql(src, reads) == sql(out, reads) == sql(ref, reads)
        assert sql(out, "pragma schema_version") == sql(ref, "pragma schema_version")
    print("three independently bound native and stock size/mode transitions passed")
    print("nine post-pragma preimages passed, four earlier preimages refused")
