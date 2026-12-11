"""Single statement dispatch on closed snapshots, compared to pinned SQL."""
from pathlib import Path
import subprocess
import sys

shell, native, scratch = sys.argv[1:]
base = Path(scratch)
main, aux = base / "main.db", base / "aux.db"


def sql(db, stmt, **kwargs):
    return subprocess.run([shell, "-batch", "-bail", db], cwd=base,
                          input=stmt.encode(), capture_output=True, **kwargs)


def run(stmt, *opts):
    return subprocess.run(
        [native, "sql", main, "--attach", "A ux", aux, *opts, stmt],
        cwd=base, capture_output=True)


for db, n in [(main, 11), (aux, 22)]:
    sql(db, f"create table t(a); insert into t(rowid,a) values(-17,{n});", check=True)

before = [db.read_bytes() for db in (main, aux)]
attach = "attach 'aux.db' as [A ux];\n"
for name, stmt, opts, binding in [
    ("from-main", "VACUUM INTO 'from-' || 'main';", [], ""),
    ("out';22", """vAcUuM /* schema */ "A uX" INTO 'out'';'||?1;""",
     ["--bind", "22"], ".parameter init\n.parameter set ?1 \"'22'\"\n"),
]:
    dest = base / name
    dest.touch()
    sql(main, attach + binding + stmt, check=True)
    ref = dest.with_suffix(".ref")
    dest.rename(ref)
    dest.touch()
    result = run(stmt, *opts)
    assert result.returncode == 0, result.stderr
    query = "pragma schema_version;select rowid,typeof(a),a from t;"
    assert sql(dest, query, check=True).stdout == sql(ref, query, check=True).stdout
    assert sql(dest, "pragma integrity_check", check=True).stdout == b"ok\n"

for stmt in ["vacuum temp", "vacuum temp into ?1"]:
    assert sql(main, stmt).returncode == run(stmt).returncode == 0
for stmt in ["vacuum unknown into 'unused'", "vacuum into ?1",
             "vacuum into 'from-main'", "vacuum into 'unused' trailing",
             "begin;vacuum into 'unused'"]:
    assert sql(main, stmt).returncode != 0 and run(stmt).returncode != 0
assert run("vacuum main").returncode != 0
assert run("vacuum into 'unused'; select 1").returncode != 0
assert not (base / "unused").exists()
assert before == [db.read_bytes() for db in (main, aux)]

# The pinned build allows 10 attached databases. VACUUM needs another
# slot internally, while VACUUM temp does not allocate a slot.
names = [f"db{i}" for i in range(9)]
opts = [x for name in names for x in ("--attach", name, str(aux))]
setup = attach + "".join(f"attach 'aux.db' as {name};" for name in names)
stmt = "vacuum into 'unused'"
assert b"too many attached" in sql(main, setup + stmt).stderr
assert b"too many attached" in run(stmt, *opts).stderr
assert run("vacuum temp", *opts).returncode == 0
assert not (base / "unused").exists()
