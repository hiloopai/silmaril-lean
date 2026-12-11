"""Bind fresh witnesses on both files and compare with pinned SQLite VACUUM."""
import hashlib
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


def four_tables(folder):
    """Four canonical tables, each with a single ascending integer index."""
    db = folder / "four-stock"
    setup = ["pragma journal_mode=delete; pragma page_size=1024; pragma auto_vacuum=none;",
             "pragma user_version=73; pragma secure_delete=on; begin;"]
    for t in "abcd":
        setup.append(f'CREATE TABLE "{t}"("id" INTEGER PRIMARY KEY, "v" INT, "payload" ANY) STRICT;')
    for t in "abcd":
        setup.append(f'CREATE INDEX "{t}v" ON "{t}"("v");')
    for t in "abcd":
        setup.append(f"""insert into "{t}" values
          (-9223372036854775808,NULL,NULL),(-8,-11,-9223372036854775808),(0,7,1.25),
          (15,7,'{t}' || char(0) || 'x'),(42,7,X'{ord(t):02X}0078'),
          (9223372036854775807,NULL,zeroblob(1400));""")
    setup.append("insert into a values(99,99,zeroblob(3000)); delete from a where id=99; commit;")
    sql(db, "\n".join(setup))
    sql(db, """pragma auto_vacuum=incremental;
        select writefile(file || '-before',readfile(file))
          from pragma_database_list where name='main';
        vacuum;""")
    (folder / "four-stock-before").rename(folder / "four-before")

    # Transplant just the updated index leaf. The original table, catalog,
    # pointer map and index count remain intact.
    damaged = folder / "four-damaged"
    original = db.read_bytes()
    damaged.write_bytes(original)
    sql(damaged, "update a set v=8 where id=15")
    updated = damaged.read_bytes()
    root = int(sql(db, "select rootpage from sqlite_schema where name='av'"))
    start, end = (root - 1) * 1024, root * 1024
    assert original[start] == updated[start] == 0x0a
    damaged.write_bytes(original[:start] + updated[start:end] + original[end:])
    assert sql(damaged, "pragma quick_check") == b"ok\n"
    assert sql(damaged, "pragma integrity_check") == b"row 4 missing from index av\n"


def two_indexes(folder):
    """Preserve the original interleaved catalog and a separate tables-first control."""
    negative = folder / "four-negative"
    sql(negative, """
        pragma page_size=512;
        CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "x" INT, "y" INTEGER) STRICT;
        CREATE TABLE "u"("x" INT, "y" REAL) STRICT;
        CREATE TABLE "z"("s" TEXT, "a" ANY, "b" BLOB) STRICT;
        CREATE UNIQUE INDEX "tz" ON "t"("x", "y");
        CREATE INDEX "ta" ON "t"("y");
        CREATE INDEX "ub" ON "u"("x");
        insert into t values(-9223372036854775808,NULL,2),(0,NULL,2),(11,4,8),(9223372036854775807,1,2);
        insert into u(rowid,x,y) values(-81,7,0.5),(12,NULL,1.0),(89,7,-2.3);
        insert into z values(char(65,0,66),X'00AB',zeroblob(3000));""")
    sql(negative, 'CREATE TABLE "w"("x" INT) STRICT;')
    assert hashlib.sha256(negative.read_bytes()).hexdigest() == (
        "1747400ed6e8419d1e3dcfa35b6d619ad03602f1558bf72a5b041982ff5afaab")
    ordered = folder / "four-ordered"
    ordered.write_bytes(negative.read_bytes())
    sql(ordered, "vacuum main")
    assert hashlib.sha256(ordered.read_bytes()).hexdigest() == (
        "57deefb76b6a311aadac2b4fed165e9c5d924032af760cc61435b9e47799ccb5")
    for src in (negative, ordered):
        dst = folder / (src.name + "-stock")
        dst.write_bytes(src.read_bytes())
        sql(dst, """pragma auto_vacuum=incremental;
            select writefile(file || '-start',readfile(file))
              from pragma_database_list where name='main';
            vacuum main;""")
        assert (folder / (dst.name + "-start")).read_bytes() == src.read_bytes()

    # Copy the two updated leaves without changing t or either index count.
    stock = folder / "four-ordered-stock"
    bad = folder / "four-two-damaged"
    original = bytearray(stock.read_bytes())
    bad.write_bytes(original)
    sql(bad, "update t set y=9 where id=11")
    updated = bad.read_bytes()
    for index in ("ta", "tz"):
        root = int(sql(stock, f"select rootpage from sqlite_schema where name='{index}'"))
        start, end = (root - 1) * 512, root * 512
        assert original[start] == updated[start] == 0x0a
        original[start:end] = updated[start:end]
    bad.write_bytes(original)
    assert sql(bad, "pragma quick_check") == b"ok\n"
    assert sql(bad, "pragma integrity_check") == (
        b"row 3 missing from index ta\nrow 3 missing from index tz\n")


def check_two_indexes(folder):
    source = folder / "four-negative"
    names = "select name from sqlite_schema order by rowid"
    interleaved = b"t\nu\nz\ntz\nta\nub\nw\n"
    ordered = b"t\nu\nz\nw\ntz\nta\nub\n"
    roots = "select rootpage from sqlite_schema order by name"
    reads = {
        "t": ("rowid,typeof(id),id,typeof(x),x,typeof(y),y", ("ta", "tz")),
        "u": ("rowid,typeof(x),x,typeof(y),printf('%!.26g',y)", ("ub",)),
        "z": ("rowid,typeof(s),hex(s),typeof(a),hex(a),typeof(b),hex(b)", ()),
        "w": ("rowid,typeof(x),x", ()),
    }
    for name in ("four-negative", "four-ordered"):
        src = folder / name
        old = sql(src, roots).splitlines()
        for suffix in ("", "-native", "-stock"):
            db = folder / (name + suffix)
            assert sql(db, "pragma quick_check; pragma integrity_check") == b"ok\nok\n"
            assert sql(db, "pragma page_size; pragma freelist_count") == b"512\n0\n"
            assert int(sql(db, "pragma auto_vacuum")) == (2 if suffix else 0)
            assert sql(db, names) == (interleaved if src == source and suffix != "-stock" else ordered)
            if suffix:
                a, b = src.read_bytes(), db.read_bytes()
                assert a[20] == b[20] == 0 and b[92:96] == b[24:28]
                for offset in (24, 40):  # Change counter and schema cookie.
                    prior = int.from_bytes(a[offset:offset + 4], "big")
                    assert int.from_bytes(b[offset:offset + 4], "big") == prior + 1
                new = sql(db, roots).splitlines()
                assert len(old) == len(new) == 7 and all(a != b for a, b in zip(old, new))
            for t, (cols, indexes) in reads.items():
                query = f"select {cols} from {t} {{}} order by rowid"
                expected = sql(source, query.format("not indexed"))
                for scan in ["not indexed", *(f"indexed by {i}" for i in indexes)]:
                    assert sql(db, query.format(scan)) == expected, (db.name, t, scan)
    print("both native replays and tables-first stock replay passed, reordered stock refused")


def check_four_tables(folder):
    before = folder / "four-before"
    catalog = "select rowid,type,name,tbl_name,sql from sqlite_schema order by rowid"
    roots = "select rootpage from sqlite_schema order by rowid"
    assert int(sql(before, "pragma freelist_count")) > 0
    original = sql(before, catalog)
    old = sql(before, roots).splitlines()

    def rows(db, t, scan):
        return sql(db, f"""select rowid,typeof(id),id,typeof(v),v,typeof(payload),
            case typeof(payload) when 'real' then printf('%!.26g',payload)
                when 'integer' then cast(payload as text)
                else hex(payload) end from "{t}" {scan} order by v,id""")

    expected = {t: rows(before, t, "not indexed") for t in "abcd"}
    assert all(len(result.splitlines()) == 6 for result in expected.values())
    for db in (before, folder / "four-native", folder / "four-stock"):
        assert sql(db, "pragma integrity_check") == b"ok\n"
        assert sql(db, "pragma page_size; pragma user_version") == b"1024\n73\n"
        assert int(sql(db, "pragma auto_vacuum")) == (0 if db == before else 2)
        assert sql(db, catalog) == original
        if db != before:
            assert int(sql(db, "pragma freelist_count")) == 0
            new = sql(db, roots).splitlines()
            assert len(old) == len(new) == 8 and all(a != b for a, b in zip(old, new))
        for t in "abcd":
            for scan in ["not indexed", f'indexed by "{t}v"']:
                assert rows(db, t, scan) == expected[t], (db.name, t, scan)
    print("four indexed tables passed independent native and stock replay and typed reads")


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
    four_tables(folder)
    two_indexes(folder)
    inputs = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("ResolvedPlan.lean"), shell, tmp], check=True)
    assert all(p.read_bytes() == image for p, image in inputs.items())
    check_four_tables(folder)
    check_two_indexes(folder)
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
