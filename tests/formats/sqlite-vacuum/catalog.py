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
    # Native allocation order only. SQLite can choose different roots.
    roots = sql(out, "select rootpage from sqlite_schema where rootpage>0 order by rowid;")
    numbers = list(map(int, roots.splitlines()))
    assert numbers == list(range(2, 2 + len(numbers))), label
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

compare("indexed", """
    pragma page_size=512;
    create table gone(n);
    create table t(k integer primary key desc, v text unique, b blob);
    create index expr on t(lower(v) desc) where k%2=1;
    create index spilled on t(b desc);
    create index empty on t(v) where k<0;
    with recursive r(i) as (values(1) union all select i+1 from r where i<90)
    insert into t(rowid,k,v,b)
        select -i,i,'ABC'||i,cast(printf('%0600d',i) as blob) from r;
    delete from t where k%11=0;
    drop table gone; analyze;
""", """
    select rowid,k,hex(v),typeof(b),hex(b) from t not indexed order by rowid;
    select rowid,lower(v) from t indexed by expr where k%2=1 order by lower(v) desc;
    select rowid,hex(b) from t indexed by spilled order by b desc;
    select * from sqlite_stat1 order by tbl,idx;
""", "delete from t where k=1; insert into t values(100,'last',x'01'); select count(*) from t;")

compare("primary", """
    pragma page_size=512;
    create table w(k text collate nocase, n int, tag text, b blob,
                   primary key(k desc,n)) without rowid;
    create index tags on w(tag,n desc);
    with recursive r(i) as (values(1) union all select i+1 from r where i<100)
    insert into w select 'Key'||(i%7),i,case when i%3!=0 then 't'||(i%8) end,
        cast(printf('%0580d',i) as blob) from r;
""", """
    select k,n,typeof(tag),hex(tag),hex(b) from w order by k desc,n;
    select tag,k,n from w indexed by tags order by tag,n desc;
    select hex(b) from w where k='KEY2' and n=9;
""", "update w set k='other' where n=9; select n from w where k='OTHER';")

# Witness two interior levels and check the very small WITHOUT ROWID
# records whose leaf padding must disappear upon promotion.
db = base / "primary.lean"
root = int(sql(db, "select rootpage from sqlite_schema where name='w'"))
image = db.read_bytes()
offset = (root - 1) * 512
assert image[offset] == 2
child = int.from_bytes(image[offset + 8:offset + 12], "big")
assert image[(child - 1) * 512] == 2

compare("tiny", """
    pragma page_size=512;
    create table t(k primary key) without rowid;
    with recursive r(i) as (values(-83) union all select i+1 from r where i<24)
    insert into t select i from r;
""", "select k from t order by k;", "delete from t where k=0; select count(*) from t;")

# Point the root's right child back to itself. Refuse before publication.
bad = bytearray(image)
bad[offset + 8:offset + 12] = root.to_bytes(4, "big")
src, out = base / "cycle", base / "cycle-out"
src.write_bytes(bad)
assert subprocess.run([native, "into", src, out], capture_output=True).returncode == 1
assert not out.exists() and src.read_bytes() == bad

for label, setup in [("zero", ""), ("sentinel", "pragma page_size=512; pragma user_version=3;")]:
    (base / (label + ".db")).touch()
    compare(label, setup, "", "create table t(x); select count(*) from t;")


def resize(src, label, size, reserve):
    before = src.read_bytes()
    ref = base / (label + ".ref")
    out = base / (label + ".lean")
    sql(src, f"pragma page_size={size}; vacuum into 'file:{ref.name}?reserve={reserve}';")
    subprocess.run([native, "into", "--page-size", str(size), "--reserve", str(reserve),
                    src, out], check=True)
    assert before == src.read_bytes()
    assert out.read_bytes()[16:21] == ref.read_bytes()[16:21]
    assert sql(out, "pragma page_size; pragma schema_version;") == sql(
        ref, "pragma page_size; pragma schema_version;")
    for db in [ref, out]:
        assert sql(db, "pragma integrity_check") == b"ok\n", db
        query = "select k,n,typeof(tag),hex(tag),hex(b) from w indexed by tags order by n"
        assert sql(db, query) == sql(src, query)
    return ref


src = base / "primary.db"
for size, reserve in [(512, 32), (512, 33), (65536, 0), (1024, 255), (4096, 0)]:
    src = resize(src, f"resize-{size}-{reserve}", size, reserve)

for option, arg in [("--page-size", "513"), ("--reserve", "256")]:
    out = base / "invalid"
    assert subprocess.run([native, "into", option, arg, src, out], capture_output=True).returncode == 1
    assert not out.exists()

# Never silently discard possible codec metadata.
reserved = bytearray((base / "resize-512-32.ref").read_bytes())
reserved[511] = 12
src = base / "codec.db"
src.write_bytes(reserved)
assert subprocess.run([native, "into", src, out], capture_output=True).returncode == 1
assert not out.exists() and src.read_bytes() == reserved

# SQLite's own insert/delete sequence leaves a four-byte gap between
# index cells on page five. The fragment count there is five in total.
compare("fragments", """
    pragma page_size=512;
    create table w(k integer primary key, b blob) without rowid;
    with recursive r(i) as (values(1) union all select i+1 from r where i<67)
    insert into w select i,zeroblob((i*28+10)%33+8) from r order by (i*28)%181;
    delete from w where k%4=0;
""", "select k,hex(b) from w order by k;", "select count(*) from w;")
bad = bytearray((base / "fragments.db").read_bytes())
assert bad[4 * 512 + 7] == 5
bad[4 * 512 + 7] = 4
src, out = base / "bad-fragments.db", base / "bad-fragments.out"
src.write_bytes(bad)
assert b"Fragmentation" in sql(src, "pragma integrity_check;")
assert subprocess.run([native, "into", src, out], capture_output=True).returncode == 1
assert not out.exists() and src.read_bytes() == bad

# The same layout occurs on rowid leaves, with four bytes between
# offsets 162 and 166 on page four.
compare("row-fragments", """
    pragma page_size=512;
    create table w(k integer primary key, b blob);
    with recursive r(i) as (values(1) union all select i+1 from r where i<73)
    insert into w select i,zeroblob((i*53+11)%39+8) from r order by (i*35)%181;
    delete from w where k%5=0;
""", "select k,hex(b) from w order by k;", "select count(*) from w;")

# A fragment can also precede the first freeblock. The minimum
# four-byte separation in btreeComputeFreeSpace is between blocks.
compare("first-block", """
    pragma page_size=512;
    create table w(k integer primary key, b blob) without rowid;
    with recursive r(i) as (values(1) union all select i+1 from r where i<82)
    insert into w select i,zeroblob((i*43+8)%48+8) from r order by (i*43)%181;
    delete from w where k%4=0;
""", "select k,hex(b) from w order by k;", "select count(*) from w;")
