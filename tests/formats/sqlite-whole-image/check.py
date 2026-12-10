"""Whole-image admission and exact ordered SQL rows on disposable snapshots."""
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
ORACLE = ROOT / "corpus/elf/sqlite" / platform.machine()
LEAN = ROOT / ".lake/build/bin/sqlite-whole-image-regression"
SOURCE = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
TABLE = "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,w INTEGER CHECK(w>0),payload);"
MODES = ("quick_check", "integrity_check")


def map_controls(build, sql, oracle):
    """Measure reference diagnostics independently of strict map agreement."""
    orders = {"absent": [6, 5, 3, 4, 1], "middle": [6, 5, 0, 3, 4, 1],
              "leading": [0, 6, 5, 3, 4, 1]}
    view = "CREATE VIEW vt AS SELECT v FROM t;"

    def control(file):
        return json.loads(subprocess.check_output([LEAN, "--map-control", file], text=True))

    def replace(file, label, page, before, after):
        # Only these 512-byte fixtures, with a single map on page 2.
        data = bytearray(file.read_bytes())
        assert 3 <= page <= len(data) // 512 < 105
        start = 512 + (page - 3) * 5
        assert data[start:start + 5] == bytes(before)
        data[start:start + 5] = bytes(after)
        changed = file.with_name(f"{file.stem}-{label}.db")
        changed.write_bytes(data)
        return changed

    observations = 0
    for vacuum in ("FULL", "INCREMENTAL"):
        for order, roots in orders.items():
            # Dropping scratch moves the last root (av) into slot 5.
            clean = build(f"map-{vacuum.lower()}-{order}", vacuum, f"""
                CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER NOT NULL);
                CREATE INDEX tv ON t(v);
                CREATE TABLE scratch(x);
                {view if order == "middle" else ""}
                CREATE TABLE a(id INTEGER PRIMARY KEY,v INTEGER NOT NULL);
                CREATE INDEX av ON a(v);
                DROP TABLE scratch;
                {view if order == "leading" else ""}
                WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<100)
                INSERT INTO t SELECT i,i FROM r;""")
            # Obtain the rightmost index child from the shared forward traversal.
            child = control(clean)["child"]
            root_bad = replace(clean, "root", 4, [1, 0, 0, 0, 0], [2, 0, 0, 0, 0])
            child_bad = replace(clean, "child", child, [5, 0, 0, 0, 4], [5, 0, 0, 0, 3])
            header = "*** in database main ***\n"
            root_row = header + "Bad ptr map entry key=4 expected=(1,0) got=(2,0)"
            child_row = (header + "Tree 4 page 4 right child: "
                         f"Bad ptr map entry key={child} expected=(5,4) got=(5,3)")
            for file, strict, row in [(clean, "owned", "ok"),
                                      (root_bad, "root", "ok" if roots[0] == 0 else root_row),
                                      (child_bad, "child", child_row)]:
                verdict = "catalog" if 0 in roots else ("pass" if strict == "owned" else strict)
                actual = control(file)
                assert actual == {"child": child, "strict": strict, "run": verdict}, (file, actual)
                for mode in MODES:
                    ops = json.loads(sql(file, ".explain off", f"EXPLAIN PRAGMA {mode}"))
                    main = [json.loads(op["p4"]) for op in ops
                            if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
                    assert main == [roots], (file, mode, main)
                    for cap in (None, "0", "1", "2", "all"):
                        rows = oracle(file, mode, cap)
                        assert rows == [row], (file, mode, cap, rows)
                        observations += 1
    return observations


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        assert hashlib.sha256((ORACLE / name).read_bytes()).hexdigest() == digest
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(file, *args):
        return subprocess.run(
            [ORACLE / "sqlite3", "-batch", "-bail", "-init", "/dev/null", "-json", file, *args],
            env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)},
            text=True, check=True, capture_output=True).stdout

    assert SOURCE in sql(":memory:", "SELECT sqlite_source_id()")

    def build(name, mode, ddl, change="", page_size=512, reserve=0):
        file = tmp / (name + ".db")
        sql(file, f"PRAGMA page_size={page_size};", f".filectrl reserve_bytes {reserve}",
            f"PRAGMA auto_vacuum={mode};" + ddl)
        assert file.read_bytes()[20] == reserve
        if change:
            sql(file, ".dbconfig defensive off", "PRAGMA writable_schema=ON;" + change)
        return file

    def copy(path):
        return Path(shutil.copyfile(DATA / path, tmp / Path(path).name))

    def oracle(file, mode, cap):
        limit = "2147483647" if cap == "all" else cap
        argument = "" if limit is None else f"({limit})"
        return [row[mode] for row in json.loads(sql(file, f"PRAGMA {mode}{argument}"))]

    comparisons = 0

    def inspect(file, quick=(), full=(), stop=None):
        nonlocal comparisons
        data = json.loads(subprocess.check_output([LEAN, file], text=True))
        assert "physicalStop" not in data, (file.name, data)
        assert data.get("logicalStop") == stop, (file.name, data)
        for field, pragma in [("pages", "page_count"), ("free", "freelist_count"),
                              ("mapped", "auto_vacuum")]:
            value = json.loads(sql(file, "PRAGMA " + pragma))[0][pragma]
            assert data[field] == (bool(value) if field == "mapped" else value)
        for mode, expected in zip(MODES, (quick, full)):
            assert oracle(file, mode, "all") == (list(expected) or ["ok"]), (file.name, mode)
            if stop:
                assert mode not in data
                continue
            n = len(expected)
            assert data[mode].keys() == {"all"} | {str(i) for i in range(n + 2)}
            for cap, view in data[mode].items():
                truncated = cap != "all" and (int(cap) or 100) < n
                want = {"rows": oracle(file, mode, cap), "total": n, "truncated": truncated}
                assert view == want, (file.name, mode, cap, view, want)
                comparisons += 1
        return data

    a = inspect(copy("Interior/data/table-index.db"))
    assert a["indexInterior"] == 7 and a["indexRecords"] == 400

    # The INTEGER keys spill even on interior pages. Repeated columns make
    # the key wide without requiring a text, expression or collation model.
    wide = build("wide", "FULL", TABLE + """
        CREATE INDEX tv ON t(v,v,v,v,v,v,v,v,v,v,v,v,v,v);
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<110)
        INSERT INTO t SELECT i,100000000000000000+i,1,NULL FROM r;""")
    a = inspect(wide)
    assert a["indexRecords"] == a["overflow"] == 110 and a["indexInterior"] > 0
    assert a["pages"] > 105 and a["mapped"]

    reserved = build("reserve", "INCREMENTAL", TABLE + """
        CREATE INDEX tv ON t(v);
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<120)
        INSERT INTO t SELECT i,i,1,CASE i WHEN 1 THEN zeroblob(1500) END FROM r;""", reserve=32)
    a = inspect(reserved)
    assert a["mapped"] and a["indexInterior"] > 0 and a["overflow"] >= 2
    big = build("big", "NONE", TABLE + "CREATE INDEX tv ON t(v);", page_size=65536)
    assert inspect(big)["indexRecords"] == 0

    # INCREMENTAL retains the dropped table's pages. Non-dense rowids
    # distinguish a cursor ordinal from the rowid in missing-entry messages.
    bulk = """
        PRAGMA ignore_check_constraints=ON;
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<120)
        INSERT INTO t SELECT i*7, i, CASE i WHEN 1 THEN 2 WHEN 89 THEN 0 ELSE i END,
            CASE i WHEN 1 THEN zeroblob(1200) END FROM r;
        CREATE TABLE scratch(x); INSERT INTO scratch VALUES(zeroblob(1500)); DROP TABLE scratch;
    """
    mixed = build("mixed", "INCREMENTAL", TABLE + "CREATE INDEX tv ON t(v);" + bulk,
                  "UPDATE sqlite_schema SET sql='CREATE INDEX tv ON t(w)' WHERE name='tv';")
    ck = "CHECK constraint failed in t"
    a = inspect(mixed, [ck], ["row 1 missing from index tv", ck, "row 89 missing from index tv"])
    assert a["free"] > 0 and a["overflow"] >= 2 and a["indexInterior"] > 0 and a["mapped"]

    unique = build("unique", "NONE", TABLE + """
        CREATE INDEX tv ON t(       v);
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<120)
        INSERT INTO t SELECT i, CASE WHEN i<=2 THEN NULL WHEN i<=5 THEN 7 ELSE i+10 END,1,NULL
            FROM r;""", "UPDATE sqlite_schema SET sql='CREATE UNIQUE INDEX tv ON t(v)' WHERE name='tv';")
    assert inspect(unique, [], ["non-unique entry in index tv"] * 2)["indexInterior"] > 0

    count = build("count", "NONE", TABLE + """
        CREATE INDEX tv ON t(v) WHERE v>1;
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<120)
        INSERT INTO t SELECT i,i,1,NULL FROM r;""",
        "UPDATE sqlite_schema SET sql='CREATE INDEX tv ON t(v)' WHERE name='tv';")
    wrong = "wrong # of entries in index tv"
    assert inspect(count, [wrong], [wrong, "row 1 missing from index tv"])["indexRecords"] == 119

    for path in ["Ownership/data/ptrmap.db", "Interior/data/spilled-index.db",
                 "Interior/data/schema-interior.db", "WithoutRowid/PrimaryIndex/data/multipage.db"]:
        inspect(copy(path), stop="declaration")
    inspect(build("autoindex", "INCREMENTAL", "CREATE TABLE a(x UNIQUE);"), stop="declaration")

    unordered = build("unordered", "NONE", TABLE + """
        CREATE INDEX tv ON t(v DESC);
        INSERT INTO t VALUES (1,1,1,NULL),(2,2,1,NULL),(3,3,1,NULL);""",
        "UPDATE sqlite_schema SET sql='CREATE INDEX tv ON t(v)' WHERE name='tv';")
    inspect(unordered, [], ["row 1 missing from index tv", "row 3 missing from index tv"],
            stop="index shape, keys or order")

    # Whole-image failure must precede any logical pass, even without row errors.
    shared = build("shared", "NONE", "CREATE TABLE a(x); CREATE TABLE b(x);",
                   "UPDATE sqlite_schema SET rootpage=2 WHERE name='b';")
    for p in MODES:
        assert oracle(shared, p, "all") == ["*** in database main ***\n2nd reference to page 2\nPage 3: never used"]
    refused = json.loads(subprocess.check_output([LEAN, shared], text=True))
    assert set(refused) == {"physicalStop"} and "secondReference" in refused["physicalStop"]
    observations = map_controls(build, sql, oracle)
    hashes = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in tmp.glob("*.db")}
    pins = Path(__file__).with_name("fixtures.sha256").read_text().splitlines()
    assert hashes == {name: digest for digest, name in map(str.split, pins)}, hashes
    print(f"{comparisons} ordered comparisons on 7 admitted images, "
          "6 logical stops, 1 ownership stop and 14 resource stops passed")
    print(f"{observations} SQLite row assertions and 18 strict pointer-map controls passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
