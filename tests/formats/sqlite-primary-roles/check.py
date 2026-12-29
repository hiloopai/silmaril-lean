"""Check primary roles in temporary SQLite 3.54.1 databases and edited copies."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
PAIR = 'CREATE TABLE "t"("a" INTEGER, "b" INT, PRIMARY KEY("B" DESC,"a")) STRICT'
DDL = {
    "alias": 'CREATE TABLE "t"("a" INTEGER, "b" INT, PRIMARY KEY("A" DESC)) STRICT',
    "inline": 'CREATE TABLE "t"("a" INTEGER PRIMARY KEY DESC, "b" INT) STRICT',
    "pair": PAIR,
    "cluster": PAIR + ", WITHOUT ROWID",
}
EXTRA = "CREATE INDEX ix ON t(b)"


def check(shell, folder):
    def sql(name, statement, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output(
            [shell, "-batch", "-init", "/dev/null", "-bail", *flags, folder / name, statement],
            text=True).splitlines()

    for form, ddl in DDL.items():
        for mixed in [False, True]:
            name = form + ("-mixed" if mixed else "")
            root = 4 if mixed else 2
            pk = form in ["inline", "pair"]
            script = "pragma page_size=4096; pragma auto_vacuum=none; "
            expected = []
            if mixed:
                script += "CREATE TABLE q(k INT UNIQUE); "
                expected += ["table|q|q|2|CREATE TABLE q(k INT UNIQUE)",
                             "index|sqlite_autoindex_q_1|q|3|<NULL>"]
            script += ddl + "; insert into t values (73,9); "
            expected.append(f"table|t|t|{root}|{ddl}")
            if pk:
                expected.append(f"index|sqlite_autoindex_t_1|t|{root+1}|<NULL>")
            if mixed:
                script += EXTRA + "; "
                expected.append(f"index|ix|t|{root+1+pk}|{EXTRA}")
            assert sql(name, script + "select sqlite_source_id()", True) == [SOURCE_ID]
            assert sql(name, "select type,name,tbl_name,rootpage,coalesce(sql,'<NULL>') "
                       "from sqlite_schema order by rowid") == expected
            image = (folder / name).read_bytes()
            assert image[(root-1)*4096] == (10 if form == "cluster" else 13)
            if pk:
                assert image[root*4096] == 10
            if form != "cluster":
                assert sql(name, "select rowid,a from t") == ["73|73" if form == "alias" else "1|73"]

    # Isolated catalog edits. No SQL is executed by the role binder.
    def edit(name, base, assignment, target="sqlite_autoindex_t_1"):
        (folder / name).write_bytes((folder / base).read_bytes())
        subprocess.check_output([shell, "-batch", "-init", "/dev/null", "-bail",
            "-cmd", ".dbconfig defensive off", folder / name, "pragma writable_schema=on; "
            f"update sqlite_schema set {assignment} where name='{target}'"])

    for name, assignment in [
        ("renamed", "name='sqlite_autoindex_t_2'"), ("owner", "tbl_name='u'"),
        ("text", "sql=''"), ("role", "type='table',sql='x'"),
        ("shared", "rootpage=2"), ("reserved", "rootpage=1")]:
        edit(name, "pair", assignment)
    edit("missing", "alias", f"sql='{PAIR}'", "t")
    edit("unexpected", "pair", f"sql='{DDL['alias']}'", "t")
    edit("collision", "alias-mixed", "name='T'", "ix")
    edit("duplicate", "pair-mixed", "name='SQLITE_AUTOINDEX_T_1'", "ix")
    # Keep all pages owned, but change the family of just one role.
    edit("owner-family", "cluster", f"sql='{DDL['alias']}'", "t")
    edit("cluster-family", "alias", f"sql='{DDL['cluster']}'", "t")
    pair = (folder / "pair").read_bytes()
    assert len(pair) == 3 * 4096
    (folder / "index-family").write_bytes(pair[:8192] + pair[4096:8192])
    # A well-laid-out empty index still binds, despite the populated owner.
    empty = (folder / "pair-mixed").read_bytes()[8192:12288]  # q's unused UNIQUE index
    assert empty[0] == 10 and empty[3:5] == bytes(2)
    (folder / "empty-index").write_bytes(pair[:8192] + empty)

    before = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)
    assert before == {p: p.read_bytes() for p in folder.iterdir()}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
