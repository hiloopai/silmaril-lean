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
