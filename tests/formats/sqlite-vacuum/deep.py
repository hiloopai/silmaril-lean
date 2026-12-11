"""Compare deep table and catalog rebuilds with the pinned shell."""
from pathlib import Path
import subprocess
import sys


shell, native, scratch = sys.argv[1:]
base = Path(scratch)


def sql(path, statement):
    return subprocess.check_output(
        [shell, "-batch", "-bail", path], input=statement.encode(), cwd=base
    )


def check(name, ddl, query, catalog=False):
    src, ref, out = [base / (name + suffix) for suffix in (".db", "-ref", "-lean")]
    sql(src, "pragma page_size=512; pragma user_version=-7; pragma application_id=42;" + ddl)
    before = src.read_bytes()
    sql(src, f"vacuum into '{ref.name}';")
    subprocess.run([native, "into", src, out], check=True)
    assert before == src.read_bytes()
    observation = """
        pragma page_size; pragma application_id; pragma user_version;
        select type,hex(name),hex(tbl_name),hex(sql) from sqlite_schema order by name;
    """ + query
    for db in (src, ref, out):
        assert sql(db, "pragma integrity_check") == b"ok\n"
        assert sql(db, observation) == sql(src, observation)
    assert sql(ref, "pragma schema_version") == sql(out, "pragma schema_version")
    assert sql(out, "pragma freelist_count") == b"0\n"
    # Inspect only the root and its right child to witness at least three levels.
    image = out.read_bytes()
    offset = 100 if catalog else 512
    assert image[offset] == 5
    child = int.from_bytes(image[offset + 8:offset + 12], "big")
    assert image[(child - 1) * 512] == 5


# 34 children fit under 33 negative separators. Child 35 must not be
# stranded alone on a non-root page. Each record occupies its own leaf.
check("signed", """
    create table t(id integer primary key, x);
    with recursive r(i) as (values(-35) union all select i+1 from r where i<-1)
    insert into t select i,zeroblob(400) from r;
    pragma schema_version=-1;
""", "select id,typeof(x),hex(x) from t order by id;")

# Page one has 100 fewer bytes than the other interior pages. The last
# catalog record also spills over several pages.
ddl = "".join(f"create table t{i}(x default '{'x'*350}');" for i in range(62))
ddl += f"create table spilled(x default '{'y'*2500}'); insert into spilled default values;"
check("catalog", ddl, "select typeof(x),hex(x) from spilled;", catalog=True)
