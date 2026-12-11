"""Compare structured primary declarations with stock SQLite 3.54.1."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
FIELDS = '"a" INTEGER, "v" TEXT, "b" INT'
CLAUSES = {
    "inline": FIELDS.replace("INTEGER", "INTEGER PRIMARY KEY DESC"),
    "single": FIELDS + ', PRIMARY KEY("A" DESC)',
    "pair": FIELDS + ', PRIMARY KEY("B" DESC, "A")',
}


def check(shell, folder):
    def sql(name, query, write=False):
        flags = [] if write else ["-readonly"]
        return subprocess.check_output(
            [shell, "-batch", "-init", "/dev/null", "-bail", *flags, folder / name, query],
            text=True).splitlines()

    for form, clause in CLAUSES.items():
        for wr in [0, 1]:
            name = f"{form}-{wr}"
            ddl = f'CREATE TABLE "t"({clause}) STRICT' + (", WITHOUT ROWID" if wr else "")
            assert sql(name, "pragma auto_vacuum=none; " + ddl + "; select sqlite_source_id()", True) == [SOURCE_ID]
            assert int.from_bytes((folder / name).read_bytes()[44:48], "big") == 4
            alias = not wr and form == "single"
            pair = form == "pair"
            expected = [f"table|t|t|2|{ddl}"]
            if not wr and not alias:
                expected.append("index|sqlite_autoindex_t_1|t|3|<NULL>")
            assert sql(name, "select type,name,tbl_name,rootpage,coalesce(sql,'<NULL>') "
                       "from sqlite_schema order by rowid") == expected
            stored, = sql(name, "select sql from sqlite_schema where type='table'")
            (folder / (name + ".sql")).write_text(stored, encoding="utf-8")
            assert sql(name, "pragma table_xinfo(t)") == [
                f"0|a|INTEGER|{int(not alias)}||{2 if pair else 1}|0",
                "1|v|TEXT|0||0|0", f"2|b|INT|{int(pair)}||{int(pair)}|0"]
            assert sql(name, "pragma index_list(t)") == ([] if alias else ["0|sqlite_autoindex_t_1|1|pk|0"])
            key = ["0|2|b|1|BINARY|1", "1|0|a|0|BINARY|1"] if pair else ["0|0|a|1|BINARY|1"]
            rest = (["2|1|v|0|BINARY|0"] if pair else ["1|1|v|0|BINARY|0", "2|2|b|0|BINARY|0"])
            fields = key + (rest if wr else [f"{len(key)}|-1||0|BINARY|0"])
            assert sql(name, "pragma index_xinfo(t)") == (fields if wr else [])
            assert sql(name, "pragma index_xinfo(sqlite_autoindex_t_1)") == ([] if alias else fields)
            if not wr:
                sql(name, "insert into t values (73,'p',9)", True)
                assert sql(name, "select rowid,a from t") == ["73|73" if alias else "1|73"]

    unknown = subprocess.run(
        [shell, "-batch", "-init", "/dev/null", "-bail", ":memory:",
         f"CREATE TABLE t({FIELDS}, PRIMARY KEY(z)) STRICT"],
        text=True, capture_output=True)
    assert unknown.returncode != 0 and "no such column: z" in unknown.stderr

    # SQLite removes the repeated clustered term. The structural checker stops.
    sql("repeated", f"create table t({FIELDS}, primary key(b DESC,B,a)) strict, without rowid", True)
    assert sql("repeated", "pragma index_xinfo(t)") == [
        "0|2|b|1|BINARY|1", "1|0|a|0|BINARY|1", "2|1|v|0|BINARY|0"]

    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
