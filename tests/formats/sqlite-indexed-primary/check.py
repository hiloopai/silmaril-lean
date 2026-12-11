"""Reopen stock composite keys, then check independent edits on scratch copies."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROLES = runpy.run_path(str(Path(__file__).resolve().parents[1] / "sqlite-primary-roles/check.py"))
DDL = ROLES["PAIR"].replace('"a"))', '"a" ASC))')
MIN, MAX = -(2 ** 63), 2 ** 63 - 1


def check(shell, folder):
    ROLES["check"](shell, folder)  # Includes the original empty-companion control and source ID.

    def sql(name, statement, write=False, error=None):
        flags = [] if write else ["-readonly"]
        result = subprocess.run(
            [shell, "-init", "/dev/null", "-bail", "-batch", *flags, folder / name, statement],
            text=True, capture_output=True)
        if error is not None:
            assert result.returncode and error in result.stderr, result
        else:
            result.check_returncode()
        return result.stdout.splitlines()

    def create(name, insert, size=4096, ddl=DDL):
        sql(name, f"pragma page_size={size}; pragma auto_vacuum=none; {ddl}; {insert}", True)
        assert int.from_bytes((folder / name).read_bytes()[44:48], "big") == 4
        assert sql(name, "select name,rootpage,coalesce(sql,'<NULL>') from sqlite_schema order by rowid") == [
            f"t|2|{ddl}", "sqlite_autoindex_t_1|3|<NULL>"]
        assert sql(name, "pragma index_xinfo(sqlite_autoindex_t_1)") == [
            "0|1|b|1|BINARY|1", "1|0|a|0|BINARY|1", "2|-1||0|BINARY|0"]

    insert = "insert into t(rowid,a,b) values "
    create("signed", insert + f"({MIN},7,5),(-3,4,5),({MAX},4,{MIN})")
    assert sql("signed", "pragma table_xinfo(t)") == ["0|a|INTEGER|1||2|0", "1|b|INT|1||1|0"]
    for values, error in [
        ("(8,7,5)", "UNIQUE constraint failed: t.b, t.a"),
        ("(8,NULL,5)", "NOT NULL constraint failed: t.a"),
        ("(8,7,NULL)", "NOT NULL constraint failed: t.b")]:
        sql("signed", insert + values, True, error)
    ordered = "select b,a,rowid from t indexed by sqlite_autoindex_t_1 order by b desc,a asc,rowid asc"
    assert sql("signed", ordered) == ["5|4|-3", f"5|7|{MIN}", f"{MIN}|4|{MAX}"]
    # Outside the profile, repeated NULL-bearing prefixes can coexist.
    create("loose", insert + "(42,NULL,9),(-5,NULL,9)", ddl=DDL.removesuffix(" STRICT"))
    assert sql("loose", ordered) == ["9||-5", "9||42"]

    create("interior", "with recursive n(i) as (values(1) union all select i+1 from n where i<120) "
           "insert into t(rowid,a,b) select i-60,i,i%5 from n", size=512)
    assert (folder / "interior").read_bytes()[1024] == 2  # Interior index page
    create("both", insert + "(-3,73,9),(4,74,9)")
    create("zero", insert + "(1,0,9)")
    create("text-key", insert + "(1,'x',9)", ddl=DDL.replace("INTEGER", "TEXT"))

    def edit(name, base, *replacements):
        data = (folder / base).read_bytes()
        for old, new in replacements:
            src, dst = bytes.fromhex(old), bytes.fromhex(new)
            assert len(src) == len(dst) and data.count(src) == 1
            data = data.replace(src, dst)
        (folder / name).write_bytes(data)

    edit("stale", "pair", ("040101090949", "04010109094a"))  # Same rowid
    assert sql("stale", "select b,a,rowid from t not indexed") == ["9|73|1"]
    assert sql("stale", "select b,a,rowid from t indexed by sqlite_autoindex_t_1") == ["9|74|1"]
    edit("bad-suffix", "pair", ("040101090949", "040101000949"))  # NULL locator
    edit("duplicate-key", "both", ("0301014a09", "0301014909"), ("04010101094a04", "04010101094904"))
    edit("null-key", "zero", ("03080109", "03000109"), ("0401080909", "0401000909"))
    data = bytearray((folder / "both").read_bytes())
    assert data[8192] == 10 and data[8195:8197] == b"\x00\x02"
    data[8200:8204] = data[8202:8204] + data[8200:8202]
    (folder / "swapped").write_bytes(data)
    before = {p: p.read_bytes() for p in folder.iterdir()}
    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)
    assert before == {p: p.read_bytes() for p in folder.iterdir()}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
