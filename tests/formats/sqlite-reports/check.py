"""Compare SQL rows on closed temporary files against the vendored SQLite ELF pair."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "Silmaril/Formats/Sqlite/Integrity"
LEAN = ROOT / ".lake/build/bin/sqlite-reports-regression"
ORACLE = ROOT / "corpus/elf/sqlite" / platform.machine()
SOURCE_ID = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
MODES = ("quick_check", "integrity_check")
MAX = "2147483647"
CHECK = "CHECK constraint failed in m"
MISSING = "row 1 missing from index ix"
DUP = "non-unique entry in index ix"
COUNT = "wrong # of entries in index ix"
M = "CREATE TABLE m(x INTEGER,y INTEGER CHECK(y>0));"


def check_cases(cases, check):
    """Keep both modes and every budget for a closed database in one worker."""
    if int(os.environ.get("CHECK_JOBS", "1")) < 8:
        return sum(check(case) for case in cases)
    # Join each wave before starting more databases. Consume results in case
    # order so a failure propagates before the next wave or the final controls.
    workers = 4
    comparisons = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for start in range(0, len(cases), workers):
            comparisons += sum(pool.map(check, cases[start:start + workers]))
    return comparisons


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        digest, filename = line.split()
        assert hashlib.sha256((ORACLE / filename).read_bytes()).hexdigest() == digest
    # The executable's DT_NEEDED uses the SONAME, unlike the corpus filename.
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(path, *args, checked=True, readonly=False):
        flags = ["-readonly"] if readonly else []
        return subprocess.run(
            [ORACLE / "sqlite3", "-batch", "-bail", "-init", "/dev/null", "-json",
             *flags, path, *args], check=checked, text=True, capture_output=True,
            env={**os.environ, "LD_LIBRARY_PATH": str(tmp), "LD_PRELOAD": ""})

    version = sql(":memory:", "SELECT sqlite_version(), sqlite_source_id()").stdout
    assert "3.54.1" in version and SOURCE_ID in version, version

    def oracle(path, mode, arg, readonly=False):
        if arg.startswith("@"):
            value = "'" + arg[1:].replace("'", "''") + "'"
        else:
            value = MAX if arg == "all" else arg
        suffix = "" if arg == "default" else f"({value})"
        proc = sql(path, f"PRAGMA {mode}{suffix}", checked=False, readonly=readonly)
        if proc.returncode:
            prefix = "no such table: "
            assert proc.returncode == 1 and not proc.stdout and prefix in proc.stderr, proc.stderr
            return {"error": prefix + proc.stderr.split(prefix, 1)[1].rstrip("\n")}
        assert not proc.stderr, proc.stderr
        return {"rows": [row[mode] for row in json.loads(proc.stdout)]}

    def native(path, mode, args):
        proc = subprocess.run([LEAN, path, mode, *args], check=True, capture_output=True, text=True)
        results = [json.loads(line) for line in proc.stdout.splitlines()]
        assert len(results) == len(args)
        return results

    def build(name, ddl, edit=""):
        path = tmp / (name + ".db")
        sql(path, "PRAGMA page_size=1024; PRAGMA auto_vacuum=NONE; " + ddl)
        if edit:
            sql(path, ".dbconfig defensive off", "PRAGMA writable_schema=ON; " + edit)
        return path

    def replace_sql(name, stmt):
        return f"UPDATE sqlite_schema SET sql='{stmt}' WHERE name='{name}';"

    # Each expected list fixes the distinguishing behavior independently of Lean.
    # Messages inside the leading b-tree row consume individual budget units.
    cases = []
    for name, table in [("Fixtures/data/valid", "q"), ("Fixtures/data/foreign-key", "p"),
                        ("Fixtures/data/text", "t"), ("Integrated/data/integrated", "u")]:
        path = tmp / (Path(name).name + ".db")
        shutil.copyfile(DATA / (name + ".db"), path)
        cases.append((path, table, [], []))

    long = build("long", M + """
        PRAGMA ignore_check_constraints=ON;
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<105)
        INSERT INTO m SELECT 1,0 FROM r;""")
    cases.append((long, "m", [CHECK] * 105, [CHECK] * 105))
    for mode in MODES:
        assert oracle(long, mode, "1", readonly=True) == {"rows": ["ok"]}

    mixed = build("mixed", M + """
        CREATE INDEX ix ON m(x);
        PRAGMA ignore_check_constraints=ON;
        INSERT INTO m(rowid,x,y) VALUES (7,2,1),(42,0,0);""",
        replace_sql("ix", "CREATE INDEX ix ON m(y)"))
    cases.append((mixed, "m", [CHECK], [MISSING, CHECK]))

    only_missing = build("only-missing", M + """
        CREATE INDEX ix ON m(x);
        INSERT INTO m(rowid,x,y) VALUES (7,2,1),(42,3,4);""",
        replace_sql("ix", "CREATE INDEX ix ON m(y)"))
    cases.append((only_missing, "m", [], [MISSING, "row 2 missing from index ix"]))

    unique = build("unique", M + """
        CREATE INDEX ix ON m(       x);
        INSERT INTO m VALUES (3,1),(3,1),(3,1),(NULL,NULL),(NULL,1);""",
        replace_sql("ix", "CREATE UNIQUE INDEX ix ON m(x)"))
    cases.append((unique, "m", [], [DUP, DUP]))

    count = build("count", M + """
        CREATE INDEX ix ON m(y) WHERE y>0;
        INSERT INTO m VALUES (2,NULL),(3,1);""",
        replace_sql("ix", "CREATE INDEX ix ON m(          y)"))
    cases.append((count, "m", [COUNT], [COUNT, MISSING]))

    ddl = "CREATE TABLE a(x INTEGER         ); CREATE TABLE b(x INTEGER         );"
    edit = "".join(replace_sql(t, f"CREATE TABLE {t}(x INTEGER NOT NULL)") for t in "ab")
    nulls = ["NULL value in b.x", "NULL value in a.x"]
    two = build("two", ddl + "INSERT INTO a VALUES(NULL);INSERT INTO b VALUES(NULL);", edit)
    cases.append((two, "a", nulls, nulls))
    shared = build("shared", ddl + "INSERT INTO a VALUES(NULL);",
                   edit + "UPDATE sqlite_schema SET rootpage=2 WHERE name='b';")
    grouped = ["*** in database main ***\n2nd reference to page 2\nPage 3: never used"] + nulls
    cases.append((shared, "a", grouped, grouped))

    shared_clean_rows = build("shared-clean-rows", ddl + "INSERT INTO a VALUES(5);",
                              edit + "UPDATE sqlite_schema SET rootpage=2 WHERE name='b';")
    cases.append((shared_clean_rows, "a", grouped[:1], grouped[:1]))

    both = build("both", M + """
        CREATE INDEX ix ON m(x); CREATE INDEX iy ON m(x);
        INSERT INTO m VALUES (2,1);""",
        "".join(replace_sql(i, f"CREATE INDEX {i} ON m(y)") for i in ["ix", "iy"]))
    cases.append((both, "m", [], ["row 1 missing from index iy", MISSING]))

    numeric = build("numeric", 'CREATE TABLE "2147483648"(x INTEGER NOT NULL);' +
                    M + "PRAGMA ignore_check_constraints=ON; INSERT INTO m VALUES (1,0);")
    cases.append((numeric, "2147483648", [CHECK], [CHECK]))

    tree = build("tree", M + """
        PRAGMA ignore_check_constraints=ON;
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<200)
        INSERT INTO m SELECT i, i % 60 FROM r;""")
    assert tree.stat().st_size > 2 * 1024
    cases.append((tree, "m", [CHECK] * 3, [CHECK] * 3))

    def check_case(case):
        path, table, quick, full = case
        comparisons = 0
        for mode, expected in zip(MODES, (quick, full)):
            total = len(expected) + int(path in (shared, shared_clean_rows))
            assert oracle(path, mode, MAX) == {"rows": expected or ["ok"]}, (path, mode)
            args = ["default", "0", "-0", "-1", "-2", "+2", "0002", MAX, "-2147483647",
                    "0x0", "-0x2", "0X7fffffff", "0x80000000",
                    "2147483648", "+2147483648", "-2147483648", "99999999999999999999",
                    "@1", "@-2", "@absent", "@ix", "@sqlite_schema", "@sqlite_master",
                    "@" + table.upper(), "all"]
            args += [str(n) for n in range(1, total + 2)]
            for arg, got in zip(args, native(path, mode, args)):
                want = oracle(path, mode, arg)
                if "rows" in want:
                    n = total
                    if arg.startswith("@") or (path == numeric and arg.lstrip("+") == "2147483648"):
                        n = 0 if want["rows"] == ["ok"] else len(want["rows"])
                        if path == long and arg == "@M":
                            n = total
                    cap = (abs(int(arg)) or 100) if arg.lstrip("+-").isdigit() else 100
                    if "0x" in arg.lower():
                        cap = abs(int(arg, 16)) or 100
                    want.update(total=n, truncated=(arg != "all" and n > cap))
                assert got == want, (path.name, mode, arg, got, want)
                comparisons += 1
            assert native(path, mode, ["short"]) == [{"exhausted": path.stat().st_size}]
        return comparisons

    comparisons = check_cases(cases, check_case)

    unordered = build("unordered", M + """
        CREATE INDEX ix ON m(y DESC); INSERT INTO m VALUES (1,1),(2,2),(3,3);""",
        replace_sql("ix", "CREATE INDEX ix ON m(     y)"))
    assert oracle(unordered, MODES[0], MAX) == {"rows": ["ok"]}
    assert oracle(unordered, MODES[1], MAX) == {"rows": [MISSING, "row 3 missing from index ix"]}
    for mode in MODES:
        assert native(unordered, mode, ["all"]) == [{"unsupported": "index shape or order"}]

    for name in ["indexed", "freelist", "overflow", "interior-freeblock"]:
        path = DATA / "Integrated/data" / (name + ".db")
        for mode in MODES:
            assert oracle(path, mode, "default", readonly=True) == {"rows": ["ok"]}
            assert "unsupported" in native(path, mode, ["all"])[0], name
    print(f"{comparisons} ordered comparisons on {len(cases)} fixtures, "
          f"{len(cases) * 2} exhaustion, 10 unsupported and 2 read-only controls passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
