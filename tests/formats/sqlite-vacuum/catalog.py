"""Snapshot observations and post-VACUUM behavior on the pinned shell."""
import subprocess
import sys
from pathlib import Path


shell, native, scratch = sys.argv[1:]
base = Path(scratch).resolve()


def sql(db, stmt):
    return subprocess.check_output(
        [shell, "-batch", "-bail", db], input=stmt.encode(), cwd=base
    )


def compare(label, setup, queries, followup):
    src, ref, out = [base / (label + suffix) for suffix in (".db", ".ref", ".lean")]
    sql(src, setup)
    before = src.read_bytes()
    sql(src, f"vacuum into '{ref.name}';")
    subprocess.run([native, "into", src, out], check=True)
    assert before == src.read_bytes()
    metadata = """
        pragma page_size; pragma encoding; pragma user_version; pragma application_id;
        select type,hex(name),hex(tbl_name),typeof(sql),hex(sql)
        from sqlite_schema order by type,name;
    """
    expected = sql(src, metadata + queries)
    for db in [src, ref, out]:
        assert sql(db, "pragma integrity_check") == b"ok\n", db
        assert sql(db, metadata + queries) == expected, db
    assert sql(out, "pragma freelist_count") == b"0\n"
    assert sql(out, "pragma schema_version") == sql(ref, "pragma schema_version")
    assert sql(out, followup) == sql(ref, followup)
    assert sql(out, "pragma integrity_check") == b"ok\n"


for enc in ["UTF-8", "UTF-16le", "UTF-16be"]:
    compare(enc, f"""
        pragma page_size=512; pragma encoding='{enc}';
        create table trash(x);
        create table "雪"(id integer primary key autoincrement,
            x text, v text generated always as (substr(x,1,1)) virtual);
        insert into "雪"(id,x) values(2,'☃'||char(0)||'🌙'), (700,'gone');
        delete from "雪" where id=700;
        alter table "雪" add column y default 'WITHOUT ROWID';
        create table log(x);
        create trigger tr after insert on "雪" begin insert into log values(new.id); end;
        create view vals as select id,x,v,y from "雪";
        drop table trash; analyze;
    """, """
        select id,typeof(x),hex(x),hex(v),hex(y) from vals;
        select hex(name),seq from sqlite_sequence;
        select * from sqlite_stat1 order by tbl,idx;
        select count(*) from log;
    """, """insert into "雪" (x) values('new'); select x from log;""")

compare("binary", """
    create table t(x);
    insert into t values(cast(x'80ff0001' as text)),(x'80ff0001'),(null),
        (1.0000000000000002),(9223372036854775807);
""", """select rowid,typeof(x),hex(x),printf('%!.26g',x) from t order by rowid;""",
        "select count(*) from t;")
