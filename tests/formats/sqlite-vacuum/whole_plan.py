"""Compare a pure checked candidate with in-place SQLite on a separate copy."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

shell = sys.argv[1]
lake = os.environ.get("LAKE", "lake")


def sql(db, *commands):
    return subprocess.check_output([shell, "-batch", "-bail", "-init", "/dev/null", db, *commands])


assert sql(":memory:", "select sqlite_source_id()").strip().endswith(
    b"555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76")
ddl = """
    pragma page_size=512; pragma auto_vacuum=NONE;
    create table discard(x);
    CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,payload);
    CREATE INDEX tv ON t(v,v,v,v,v,v,v,v,v,v,v,v,v,v);
    with recursive r(i) as (values(-55) union all select i+1 from r where i<54)
    insert into t select i,100000000000000000+i,
      case i when -3 then zeroblob(1536) when 0 then X'FEFDFAFC' end from r;
    drop table discard;
"""
obs = """
    pragma page_size; pragma auto_vacuum;
    select type,name,tbl_name,sql from sqlite_schema order by name;
    select id,typeof(v),v,typeof(payload),hex(payload) from t not indexed order by id;
    select v,id from t indexed by tv order by v,id;
"""

with tempfile.TemporaryDirectory() as tmp:
    src, ref, dst, other, stale = (Path(tmp) / p for p in ("src", "ref", "dst", "other", "stale"))
    sql(src, ddl)
    sql(other, ddl.replace("FEFDFAFC", "FEFDFAFB"))
    sql(stale, ddl.replace("tv ON t(v,", "tv ON t(id,"))
    sql(stale, ".dbconfig defensive off", """pragma writable_schema=on;
        update sqlite_schema set sql=replace(sql,'tv ON t(id,','tv ON t(v,') where name='tv';""")
    assert sql(stale, "pragma quick_check") == b"ok\n"
    assert b"missing from index tv" in sql(stale, "pragma integrity_check")
    before = src.read_bytes()
    ref.write_bytes(before)
    sql(ref, "vacuum")
    subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                    Path(__file__).with_name("WholePlan.lean"), src, dst, other, stale], check=True)
    assert src.read_bytes() == before
    for path in (src, ref, dst, other):
        assert sql(path, "pragma integrity_check") == b"ok\n"
    assert sql(src, obs) == sql(ref, obs) == sql(dst, obs)
    assert sql(dst, "pragma schema_version") == sql(ref, "pragma schema_version")
    roots = "select rootpage from sqlite_schema order by rowid"
    assert sql(src, roots) != sql(dst, roots)
    assert sql(dst, "pragma freelist_count") == b"0\n"
    print("indexed and spilled rollback candidate ok")

    for mode in range(3):
        db = Path(tmp) / str(mode)
        sql(db, "pragma page_size=512;", ".filectrl reserve_bytes 16",
            ddl.replace("auto_vacuum=NONE", f"auto_vacuum={mode}"))
        assert db.read_bytes()[20] == 16
    many = Path(tmp) / "many"
    sql(many, "pragma page_size=512; CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,payload);"
        + "".join(f"CREATE INDEX i{n} ON t(v);" for n in range(106))
        + "insert into t values(7,3,null);")
    empty = Path(tmp) / "empty"
    sql(empty, "pragma page_size=512; create table t(x); drop table t;")
    sources = {db: db.read_bytes() for db in [Path(tmp) / str(i) for i in range(3)] + [empty, many]}
    subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                    Path(__file__).with_name("WholePlan.lean"), tmp], check=True)
    for db, data in sources.items():
        assert db.read_bytes() == data
        for mode in ([2] if db == many else range(3)):
            out = Path(tmp) / f"{db.name}-{mode}"
            ref.write_bytes(data)
            sql(ref, f"pragma auto_vacuum={mode}; vacuum;")
            for path in (ref, out):
                assert sql(path, "pragma auto_vacuum") == f"{mode}\n".encode()
                assert sql(path, "pragma freelist_count") == b"0\n"
                assert sql(path, "pragma integrity_check") == b"ok\n"
            assert out.read_bytes()[20] == ref.read_bytes()[20]
            assert sql(out, "pragma schema_version") == sql(ref, "pragma schema_version")
            if db == empty:
                assert sql(out, "pragma page_count") == b"1\n"
                continue
            if db == many:
                roots = set(map(int, sql(out, "select rootpage from sqlite_schema").splitlines()))
                assert roots == set(range(3, 111)) - {105}
                assert sql(out, obs.replace("by tv", "by i105")) == sql(ref, obs.replace("by tv", "by i105"))
                continue
            assert int(sql(out, "pragma page_count")) > 102
            assert sql(out, obs) == sql(ref, obs)
            for path in (out, ref):
                sql(path, """create table moved(n); insert into moved values(zeroblob(3000));
                    delete from t where id < 0; drop table moved; pragma incremental_vacuum;""")
                assert sql(path, "pragma integrity_check") == b"ok\n"
            assert sql(out, obs) == sql(ref, obs)
    print("nine mode transitions, three empty catalogs and roots crossing a map ok")

    for label, reserve in (("wide", 16), ("reserve", 64)):
        db = Path(tmp) / label
        sql(db, "pragma page_size=4096;", f".filectrl reserve_bytes {reserve}",
            ddl.replace("page_size=512", "page_size=4096").replace("auto_vacuum=NONE", "auto_vacuum=FULL"))
        sources[db] = db.read_bytes()
        assert sources[db][20] == reserve
    subprocess.run([lake, "env", "lean", "-DwarningAsError=true", "--run",
                    Path(__file__).with_name("WholePlan.lean"), tmp, "resize"], check=True)
    for name, mode, size in (("0", 1, 4096), ("1", 2, 65536), ("2", 0, 1024),
                             ("wide", 2, 512), ("reserve", 1, 512)):
        src, out = Path(tmp) / name, Path(tmp) / (name + "-resized")
        assert src.read_bytes() == sources[src]
        ref.write_bytes(sources[src])
        sql(ref, f"pragma page_size={size}; pragma auto_vacuum={mode}; vacuum;")
        actual = 1024 if name == "reserve" else size
        for path in (out, ref):
            assert sql(path, "pragma integrity_check") == b"ok\n"
            assert int(sql(path, "pragma page_size")) == actual
            assert int(sql(path, "pragma auto_vacuum")) == mode
            assert path.read_bytes()[20] == sources[src][20]
        assert sql(out, "pragma schema_version;" + obs) == sql(ref, "pragma schema_version;" + obs)
    print("five checked size and mode changes ok")
