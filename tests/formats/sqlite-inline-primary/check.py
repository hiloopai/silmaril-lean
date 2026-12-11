"""Check exact catalog and metadata on disposable SQLite 3.54.1 files."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def check(shell, folder):
    def sql(name, query, write=False):
        args = [shell, "-batch", "-init", "/dev/null", "-bail"]
        if not write:
            args.append("-readonly")
        return subprocess.check_output([*args, folder / name, query], text=True).splitlines()

    def create(name, ddl):
        assert sql(name, "pragma page_size=512; pragma auto_vacuum=none; " + ddl +
                   "; select sqlite_source_id()", True) == [SOURCE_ID]

    for ty in ["INT", "INTEGER"]:
        for desc in [0, 1]:
            for wr in [0, 1]:
                name = f"{ty}-{desc}-{wr}"
                sort = " DESC" if desc else ""
                tail = ", WITHOUT ROWID" if wr else ""
                ddl = f'CREATE TABLE "t"("payload" TEXT, "k" {ty} PRIMARY KEY{sort}) STRICT{tail}'
                create(name, ddl)
                alias = not wr and ty == "INTEGER" and not desc
                catalog = [f"table|t|t|2|{ddl}"]
                if not wr and not alias:
                    catalog.append("index|sqlite_autoindex_t_1|t|3|<NULL>")
                assert sql(name, "select type,name,tbl_name,rootpage,coalesce(sql,'<NULL>') "
                           "from sqlite_schema order by rowid") == catalog
                assert sql(name, "pragma table_xinfo(t)") == [
                    "0|payload|TEXT|0||0|0", f"1|k|{ty}|{int(not alias)}||1|0"]
                fields = [f"0|1|k|{desc}|BINARY|1",
                          "1|0|payload|0|BINARY|0" if wr else "1|-1||0|BINARY|0"]
                assert sql(name, "pragma index_list(t)") == ([] if alias else ["0|sqlite_autoindex_t_1|1|pk|0"])
                assert sql(name, "pragma index_xinfo(sqlite_autoindex_t_1)") == ([] if alias else fields)
                assert sql(name, "pragma index_xinfo(t)") == (fields if wr else [])
                assert (folder / name).read_bytes()[512] == (0x0a if wr else 0x0d)
                if not wr:
                    sql(name, "insert into t(k) values(73)", True)
                    assert sql(name, "select rowid,k from t") == ["73|73" if alias else "1|73"]

    create("plain", 'CREATE TABLE "t"("payload" TEXT, "k" INTEGER) STRICT')
    create("table-key", 'CREATE TABLE "t"("payload" TEXT, "k" INTEGER, PRIMARY KEY("k" DESC)) STRICT')
    for name, pk in [("plain", 0), ("table-key", 1)]:
        assert sql(name, "pragma table_xinfo(t)")[-1] == f"1|k|INTEGER|0||{pk}|0"
        assert sql(name, "select type,name from sqlite_schema") == ["table|t"]
        assert sql(name, "pragma index_xinfo(sqlite_autoindex_t_1)") == []
    create("wide", 'CREATE TABLE "other"("z" TEXT PRIMARY KEY DESC, "v" REAL NOT NULL, '
           '"p" ANY, "q" BLOB) STRICT, WITHOUT ROWID')
    assert sql("wide", "pragma index_xinfo(other)") == [
        "0|0|z|1|BINARY|1", "1|1|v|0|BINARY|0", "2|2|p|0|BINARY|0", "3|3|q|0|BINARY|0"]

    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
