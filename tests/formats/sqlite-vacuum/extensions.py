"""Check real extension queries and writes after rebuilding their storage."""
from pathlib import Path
import subprocess
import sys

shell, native, scratch = sys.argv[1:]
base = Path(scratch)
src, ref, out = [base / name for name in ("ext.db", "ext.ref", "ext.lean")]


def sql(path, stmt):
    return subprocess.check_output([shell, "-batch", "-bail", path], cwd=base,
                                   input=stmt.encode())


sql(src, """
    pragma page_size=512;
    create virtual table docs using fts5(body, prefix='3 4');
    create virtual table boxes using rtree(id,lo,hi);
    create table t(id integer primary key, x text unique);
    with recursive r(i) as (values(1) union all select i+1 from r where i<90)
    insert into t select i,'term'||i from r;
    insert into docs(rowid,body) select id,x||' common' from t;
    insert into boxes select id,id,id+0.5 from t;
    delete from docs where rowid=4;
    delete from boxes where id=9;
    analyze;
""")
assert int(sql(src, "select count(*) from sqlite_stat4")) > 0
before = src.read_bytes()
sql(src, "vacuum into 'ext.ref';")
subprocess.run([native, "sql", src, "vacuum into 'ext.lean';"], check=True, cwd=base)
assert src.read_bytes() == before
query = """
    select type,name,tbl_name,typeof(sql),hex(sql) from sqlite_schema order by type,name;
    select tbl,idx,neq,nlt,ndlt,hex(sample) from sqlite_stat4 order by tbl,idx,sample;
    select rowid,body from docs where docs match 'term* AND common' order by rowid;
    select * from boxes where hi>=5 and lo<37 order by id;
"""
expected = sql(src, query)
for db in (ref,out):
    assert sql(db, query) == expected
    assert sql(db, "pragma integrity_check; select rtreecheck('boxes');") == b"ok\nok\n"
    assert sql(db, """
        insert into docs(docs) values('integrity-check');
        insert into docs(rowid,body) values(900,'new');
        select rowid from docs where docs match 'new';
        update boxes set lo=-3 where id=2;
        select id from boxes where lo<0;
        pragma integrity_check;
    """) == b"900\n2\nok\n"
