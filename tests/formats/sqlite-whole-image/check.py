"""Whole-image admission and exact ordered SQL rows on disposable snapshots."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import islice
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


def map_controls(build, sql, oracle_caps):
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
                    caps = (None, "0", "1", "2", "all")
                    for cap, rows in oracle_caps(file, mode, caps):
                        assert rows == [row], (file, mode, cap, rows)
                        observations += 1
    return observations


def rootless_controls(tmp, build, sql, oracle_caps):
    table = "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER NOT NULL);"
    spare = table.replace(" t(", " a(")
    view = "CREATE VIEW vt AS SELECT v FROM t;"
    counts = {"comparisons": 0, "images": 0, "strict stops": 0, "reference stops": 0}

    def check(file, strict=None, hidden=0, refusal=None):
        data = json.loads(subprocess.check_output([LEAN, "--rootless", file], text=True))
        counts["images"] += 1
        for field, expected in [("strictStop", strict), ("referenceStop", refusal)]:
            if expected is None:
                assert field not in data, (file.name, data)
            else:
                assert expected in data.get(field, ""), (file.name, field, data)
        if strict:
            counts["strict stops"] += 1
        else:
            roots = json.loads(sql(file, "SELECT rootpage FROM sqlite_schema "
                                         "WHERE rootpage>0 ORDER BY rowid") or "[]")
            assert data["claims"] == [1] + [r["rootpage"] for r in roots], (file.name, data)
        if refusal:
            counts["reference stops"] += 1
        else:
            assert data["hidden"] == hidden, (file.name, data)
        for mode in MODES:
            if not refusal:
                ops = json.loads(sql(file, ".explain off", f"EXPLAIN PRAGMA {mode}"))
                main = [json.loads(op["p4"]) for op in ops
                        if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
                assert main == [data["roots"]], (file.name, mode, main, data["roots"])
            assert set(data[mode]) == {"default", "0", "1", "2", "3", "4", "all"}
            if refusal and strict:
                expected = ((cap, None) for cap in data[mode])
            else:
                expected = oracle_caps(file, mode, data[mode])
            for cap, rows in expected:
                obs = data[mode][cap]
                if not refusal:
                    counts["comparisons"] += 1
                assert obs["reference"] == (None if refusal else rows), (file.name, mode, cap, obs)
                assert obs["strict"] == (None if strict else rows), (file.name, mode, cap, obs)
        return data

    # Reuse the 18 pinned map controls and add simultaneous root and child errors.
    for mode in ("full", "incremental"):
        for order in ("absent", "middle", "leading"):
            stem = f"map-{mode}-{order}"
            check(tmp / f"{stem}.db")
            hidden = int(order == "leading")
            root = tmp / f"{stem}-root.db"
            child = tmp / f"{stem}-child.db"
            check(root, "Problem.entry", hidden)
            check(child, "Problem.entry")
            both = tmp / f"{stem}-both.db"
            image = bytearray(child.read_bytes())
            image[517:522] = root.read_bytes()[517:522]
            both.write_bytes(image)
            check(both, "Problem.entry", hidden)

    # Delete the last rooted object from the catalog on a disposable copy.
    # Auto-vacuum also retains the old largest-root field. Test it independently.
    for mode in ("NONE", "FULL", "INCREMENTAL"):
        for leading in (False, True):
            stem = f"roots-{mode.lower()}-{'leading' if leading else 'later'}"
            ddl = table + spare + view if leading else view + table + spare
            clean = build(stem, mode, ddl)
            check(clean)
            mapped = mode != "NONE"
            orphan = build(stem + "-unused", mode, ddl, "DELETE FROM sqlite_schema WHERE name='a';")
            check(orphan, "neverUsed", (1 + mapped) if leading else 0)
            if mapped:
                image = bytearray(clean.read_bytes())
                assert int.from_bytes(image[52:56], "big") == 4
                image[52:56] = (3).to_bytes(4, "big")
                stale = tmp / f"{stem}-largest.db"
                stale.write_bytes(image)
                check(stale, "Problem.largest", int(leading))

    trigger = "CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; END;"
    check(build("roots-trigger", "FULL", table + trigger + view))
    check(build("roots-only", "FULL", "CREATE VIEW vv AS SELECT 1;"))
    bulk = build("roots-overflow", "INCREMENTAL", TABLE + view + """
        CREATE INDEX tv ON t(v);
        INSERT INTO t VALUES(7,12,1,zeroblob(1600));
        CREATE TABLE scratch(x); INSERT INTO scratch VALUES(zeroblob(1500)); DROP TABLE scratch;
    """)
    assert json.loads(sql(bulk, "PRAGMA freelist_count"))[0]["freelist_count"] > 0
    check(bulk)
    for leading in (False, True):
        stem = "roots-mixed-" + ("leading" if leading else "later")
        ddl = TABLE + view if leading else view + TABLE
        ddl += """
            CREATE INDEX tv ON t(v);
            PRAGMA ignore_check_constraints=ON;
            INSERT INTO t VALUES (7,1,2,NULL),(14,3,0,NULL);
        """
        mixed = build(stem, "FULL", ddl,
                      "UPDATE sqlite_schema SET sql='CREATE INDEX tv ON t(w)' WHERE name='tv';")
        data = check(mixed)
        assert data["quick_check"]["1"]["strict"] == ["CHECK constraint failed in t"]
        assert data["integrity_check"]["1"]["strict"] == ["row 1 missing from index tv"]
        image = bytearray(mixed.read_bytes())
        assert image[517:522] == bytes([1, 0, 0, 0, 0])
        image[517] = 2
        bad = tmp / f"{stem}-map.db"
        bad.write_bytes(image)
        check(bad, "Problem.entry", int(leading))

    unknown = build("roots-unknown", "NONE", table + "CREATE VIEW vt AS SELECT id FROM t;")
    check(unknown, "rootless declaration", refusal="rootless declaration")
    for case, change in [("table-zero", "SET rootpage=0 WHERE name='t'"),
                         ("view-positive", "SET rootpage=2 WHERE name='vt'"),
                         ("view-owner", "SET tbl_name='t' WHERE name='vt'")]:
        invalid = build("roots-" + case, "NONE", table + view, "UPDATE sqlite_schema " + change)
        check(invalid, "Stop.catalog", refusal="Stop.catalog")
    shared = build("roots-shared", "NONE", table + spare + view,
                   "UPDATE sqlite_schema SET rootpage=2 WHERE name='a'")
    check(shared, "secondReference", refusal="reference ownership order")
    # Leading zero must not convert an unsupported rendering into success.
    for name, page, original, parent, why in [
        ("nonright", 7, [5, 0, 0, 0, 4], 3, "child diagnostic context"),
        ("undecodable", 4, [1, 0, 0, 0, 0], 3, "undecodable map entry"),
    ]:
        image = bytearray((tmp / "map-full-leading.db").read_bytes())
        offset = 512 + 5 * (page - 3)
        assert image[offset:offset + 5] == bytes(original)
        image[offset + 4] = parent
        bad = tmp / f"roots-{name}.db"
        bad.write_bytes(image)
        check(bad, "Problem.entry", refusal=why)
    return counts


def order_controls(build, sql, oracle, inspect):
    """Check report bindings against EXPLAIN and physical claims against rowid order."""
    def tables(names, nullable=False):
        suffix = "" if nullable else " NOT NULL"
        return "".join(f"CREATE TABLE {n}(id INTEGER PRIMARY KEY,v INTEGER{suffix});"
                       for n in names)

    require_value = ("UPDATE sqlite_schema SET sql=replace(sql,'v INTEGER)',"
                     "'v INTEGER NOT NULL)') WHERE type='table';")

    def check(file, quick=(), full=(), nulls=False, stop=None, vector=None):
        catalog = json.loads(sql(file, "SELECT name,rootpage FROM sqlite_schema ORDER BY rowid"))
        names = {r["rootpage"]: r["name"] for r in catalog}
        for mode in MODES:
            ops = json.loads(sql(file, ".explain off", f"EXPLAIN PRAGMA {mode}"))
            roots, = [json.loads(op["p4"]) for op in ops
                      if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
            assert sorted(roots) == sorted([1, *names]), (file, roots)
            if vector is not None:
                assert roots == vector, (file, mode, roots, vector)
            vector = roots
        bindings = [[names[r], r] for r in vector if r != 1]
        if nulls:
            quick = full = [f"NULL value in {n}.v" for n, _ in bindings]
        data = inspect(file, quick, full, stop)
        assert data["claims"] == [1, *names], (file, data["claims"], names)
        if stop is None:
            assert data["bindings"] == bindings, (file, data["bindings"], bindings)
        for mode, errors in zip(MODES, (quick, full)):
            # inspect compares unlimited and every cap through saturation on
            # success. A stopped Lean run has no SQL rows, even at cap 1.
            if stop is None:
                assert oracle(file, mode, None) == data[mode]["0"]["rows"], (file, mode)
            else:
                for cap in (None, "0", "1", "2"):
                    want = list(errors[:int(cap or 0) or 100]) or ["ok"]
                    assert oracle(file, mode, cap) == want, (file, mode, cap)
        return data

    for n in (3, 4, 5, 29, 30):
        # Mix_38 collides with sqlite_master after e opened a new bucket.
        # Dropping the implicit entry early would put Mix_38 ahead of e.
        names = list("abcd"[:n]) if n <= 4 else [f"T_{i}" for i in range(n)]
        if n == 5:
            names = ["a", "b", "c", "e", "Mix_38"]
        vector = {3: [4, 3, 2, 1], 4: [1, 2, 5, 3, 4], 5: [5, 6, 1, 2, 3, 4]}.get(n)
        for bad in (False, True):
            ddl = tables(names, bad) + "".join(
                f"INSERT INTO {t} VALUES(7,{'NULL' if bad else i});" for i, t in enumerate(names))
            file = build(f"order-{n}-{'nulls' if bad else 'clean'}", "NONE", ddl,
                         require_value if bad else "", page_size=4096)
            check(file, nulls=bad, stop="schema hash order" if n == 30 else None, vector=vector)

    # Two count errors precede all row failures. Full interleaves missing
    # entries with a shared NOT NULL failure. Quick projects before capping.
    indexes = "CREATE INDEX av ON a(v);CREATE INDEX cv ON c(v);"
    mixed = build("order-mixed", "FULL", tables("abcd", True) +
                  indexes.replace("(v)", "(v) WHERE v>1") +
                  "INSERT INTO a VALUES(7,1);INSERT INTO c VALUES(7,1);INSERT INTO d VALUES(7,NULL);",
                  require_value + "UPDATE sqlite_schema SET sql=replace(sql,' WHERE v>1','') "
                  "WHERE type='index';", page_size=4096)
    counts = ["wrong # of entries in index av", "wrong # of entries in index cv"]
    null = "NULL value in d.v"
    check(mixed, counts + [null], counts + ["row 1 missing from index av", null,
                                           "row 1 missing from index cv"], vector=[1, 3, 7, 6, 4, 5, 8])

    clean = build("order-indexed", "FULL", "CREATE TABLE scratch(x);" + tables("abcd") +
                  indexes + "DROP TABLE scratch;INSERT INTO a VALUES(7,1);INSERT INTO c VALUES(9,2);",
                  page_size=4096)
    before = check(clean)
    moved = clean.with_name("order-rebuilt.db")
    shutil.copyfile(clean, moved)
    sql(moved, "VACUUM")
    after = check(moved)
    assert before["mapped"] and after["mapped"] and before["bindings"] != after["bindings"]
    assert [n for n, _ in before["bindings"]] == [n for n, _ in after["bindings"]]

    # Exact stock-clean four-table control. The composite UNIQUE index
    # precedes an ordinary index on t. Table w is declared after both.
    stock = build("order-stock", "NONE", """
        CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "x" INT, "y" INTEGER) STRICT;
        CREATE TABLE "u"("x" INT, "y" REAL) STRICT;
        CREATE TABLE "z"("s" TEXT, "a" ANY, "b" BLOB) STRICT;
        CREATE UNIQUE INDEX "tz" ON "t"("x", "y");
        CREATE INDEX "ta" ON "t"("y");
        CREATE INDEX "ub" ON "u"("x");
        INSERT INTO t VALUES(-9223372036854775808,NULL,2),(0,NULL,2),(11,4,8),(9223372036854775807,1,2);
        INSERT INTO u(rowid,x,y) VALUES(-81,7,0.5),(12,NULL,1.0),(89,7,-2.3);
        INSERT INTO z VALUES(char(65,0,66),X'00AB',zeroblob(3000));""")
    sql(stock, 'CREATE TABLE "w"("x" INT) STRICT;')
    assert check(stock, vector=[13, 1, 2, 6, 5, 3, 7, 4])["overflow"] == 5
    check(build("order-two-indexes", "NONE", tables("abcd") + indexes + "CREATE INDEX ax ON a(v);",
                page_size=4096))

    def check_indexes(file, a, c, bad, vector):
        counts = [f"wrong # of entries in index {i}" for i in a + c if i != "au"]
        first = ["non-unique entry in index au" if i == "au" else
                 f"row 1 missing from index {i}" for i in a]
        second = [f"row 2 missing from index {i}" for i in a if i != "au"]
        quick = counts + [null]
        full = counts + first + second + [null] + [f"row 1 missing from index {i}" for i in c]
        data = check(file, quick if bad else [], full if bad else [], vector=vector)
        assert [n for n, _ in data["bindings"]] == ["a", *a, "d", "b", "c", *c]
        return data

    # Same numeric root vector, different indexes in those slots. Five
    # explicit declarations also trigger growth of the separate idxHash.
    # Alternate owners across table declarations. Put UNIQUE first/last.
    for tag, order in [("forward", ("au", "cv", "av", "cx", "ax")),
                       ("reverse", ("ax", "cx", "av", "cv", "au"))]:
        for bad in (False, True):
            def index(i):
                name = order[i]
                unique = "UNIQUE " if name == "au" and not bad else ""
                where = " WHERE v>1" if name != "au" and bad else ""
                return f"CREATE {unique}INDEX {name} ON {name[0]}(v){where};"

            ddl = (tables("a") + index(0) + tables("bc") + index(1) + index(2) +
                   tables("d", bad) + index(3) + index(4) +
                   f"INSERT INTO a VALUES(7,1),(11,{1 if bad else 2});INSERT INTO c VALUES(7,1);" +
                   f"INSERT INTO d VALUES(7,{'NULL' if bad else 3});")
            change = (require_value + "UPDATE sqlite_schema SET sql=replace(sql,' WHERE v>1','');"
                      "UPDATE sqlite_schema SET sql='CREATE UNIQUE INDEX au ON a(v)' WHERE name='au';")
            file = build(f"order-{tag}-{'errors' if bad else 'clean'}", "FULL", ddl,
                         change if bad else "", page_size=4096)
            a = [order[i] for i in (4, 2, 0)]
            c = [order[i] for i in (3, 1)]
            data = check_indexes(file, a, c, bad, [1, 3, 11, 8, 4, 9, 5, 6, 10, 7])
            if tag == "forward" and bad:
                # Preserve every name/root pair. Move only one catalog row
                # past a later sibling, so descending root order is wrong.
                relinked = file.with_name("order-relinked.db")
                shutil.copyfile(file, relinked)
                sql(relinked, ".dbconfig defensive off",
                    "PRAGMA writable_schema=ON;UPDATE sqlite_schema SET rowid=42 WHERE name='av';")
                other = check_indexes(relinked, ["av", "ax", "au"], c, True,
                                      [1, 3, 8, 11, 4, 9, 5, 6, 10, 7])
                assert dict(other["bindings"]) == dict(data["bindings"])
                assert other["quick_check"]["1"] != data["quick_check"]["1"]

    # An early index has no owner when SQLite parses it. A final-name
    # lookup alone would incorrectly admit this catalog.
    early = build("order-early-index", "NONE", tables("abcd") + indexes + "CREATE INDEX ax ON a(v);",
                  "UPDATE sqlite_schema SET rowid=-1 WHERE name='ax';", page_size=4096)
    refused = json.loads(subprocess.check_output([LEAN, early], text=True))
    assert refused.get("logicalStop") == "schema hash profile", refused
    for mode in MODES:
        try:
            oracle(early, mode, "all")
        except subprocess.CalledProcessError as e:
            assert "no such table" in e.stderr and not e.stdout, e.stderr
        else:
            raise AssertionError("expected schema load error")

    auto = build("order-replace", "NONE", tables("abc") +
                 "CREATE TABLE d(v INT UNIQUE ON CONFLICT REPLACE);CREATE INDEX dx ON d(v);")
    inspect(auto, stop="declaration")

    for label, ddl, change in [
        ("index-spelling", tables("abcd") + indexes + "CREATE INDEX ax ON a(v);",
         "UPDATE sqlite_schema SET tbl_name='A' WHERE name='ax';"),
        ("unicode", tables(["a", "b", "c", "café"]), ""),
        ("spelling", tables("abcd"), "UPDATE sqlite_schema SET name='D' WHERE name='d';"),
    ]:
        check(build("order-" + label, "NONE", ddl, change, page_size=4096), stop="schema hash profile")

    # The small path must retain support even with two indexes on a table.
    check(build("order-small-indexes", "NONE", tables("abc") + indexes + "CREATE INDEX ax ON a(v);",
                page_size=4096))
    for label, ddl, change, reason in [
        ("shared", tables("abcd"), "UPDATE sqlite_schema SET rootpage=2 WHERE name='b';",
         "secondReference"),
        ("view", tables("abcd") + "CREATE VIEW vv AS SELECT 1;", "", "Stop.catalog"),
    ]:
        file = build("order-" + label, "NONE", ddl, change, page_size=4096)
        data = json.loads(subprocess.check_output([LEAN, file], text=True))
        assert set(data) == {"physicalStop"} and reason in data["physicalStop"], (file, data)


def combined_images(build, tables, require_value):
    # Exactly four explicit indexes. idxHash never attempts a resize, so
    # the benign allocations observed below belong to tblHash alone.
    for n in (29, 30, 31, 127, 128, 129):
        names = ["a"] + [f"T_{i}" for i in range(1, n - 1)]
        # At 31, insert c at the denied resize to distinguish retry order
        # from immediate success even after both schedules reach 64 buckets.
        names.insert(29 if n == 31 else 2, "c")
        for tag, order in [("forward", ("au", "cv", "av", "cu")),
                           ("reverse", ("av", "cu", "au", "cv"))]:
            for bad in (False, True):
                def index(i):
                    name = order[i]
                    unique = "UNIQUE " if name == "cu" or (name == "au" and not bad) else ""
                    where = " WHERE v>1" if bad and name != "au" else ""
                    return f"CREATE {unique}INDEX {name} ON {name[0]}(v){where};"

                # Interleave index creation and table-hash growth. The
                # stored declarations on every final copy are unconditional.
                split = names.index("c") + 1
                ddl = (tables(names[:1], bad) + index(0) + tables(names[1:split], bad) +
                       index(1) + tables(names[split:], bad) + index(2) + index(3) +
                       f"INSERT INTO a VALUES(7,1),(11,{1 if bad else 2});INSERT INTO c VALUES(7,1);" +
                       "".join(f"INSERT INTO {t} VALUES(7,{'NULL' if bad else 3});"
                               for t in names if t not in ("a", "c")))
                change = (require_value + "UPDATE sqlite_schema SET sql=replace(sql,' WHERE v>1','');"
                          "UPDATE sqlite_schema SET sql='CREATE UNIQUE INDEX au ON a(v)' WHERE name='au';")
                file = build(f"combined-{n}-{tag}-{'errors' if bad else 'clean'}", "FULL",
                             "BEGIN;" + ddl + "COMMIT;", change if bad else "", page_size=4096)
                yield file, n, order, bad


def check_images(cases, check):
    """Check disjoint snapshots in bounded waves; merge only completed counts."""
    # Make exports CHECK_JOBS for wide CI runs. Stay serial otherwise.
    workers = 4 if int(os.environ.get("CHECK_JOBS", "1")) >= 8 else 1
    cases = iter(cases)
    totals = Counter({"images": 0, "shell rows": 0, "library rows": 0, "stops": 0})
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while wave := list(islice(cases, workers)):
            for counts in pool.map(check, wave):
                totals.update(counts)
    return totals


def resize_controls(tmp, build, sql, oracle_caps):
    """Compare the opt-in path with the shell and isolated library allocation histories."""
    assert "MALLOC_SOFT_LIMIT=1024" in sql(":memory:", "PRAGMA compile_options")
    assert "MAX_SCHEMA=10000000" in sql(":memory:", "PRAGMA compile_options")
    exe = tmp / "resize"
    header = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100"
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-I", header,
                    Path(__file__).with_name("resize.c"), ORACLE / "libsqlite3.so",
                    "-lm", "-o", exe], check=True)

    def lean(file, denied=0):
        return json.loads(subprocess.check_output(
            [LEAN, "--allocation", str(denied), file], text=True))

    def library(stats, file, mode, denied, events, data, roots=None):
        # One fresh process, opening the same file read-only. Never change
        # the shell allocator. The fixtures have fewer than five indexes.
        size = {0: 0, 5: 240, 31: 1024}[denied]
        lines = subprocess.check_output(
            [exe, file, str(size), mode], text=True,
            env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)}).splitlines()
        assert lines[0].endswith(SOURCE)
        sizes = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("ALLOC ")]
        assert sizes == events, (file, mode, denied, sizes, events)
        vector, = [json.loads(s[6:]) for s in lines if s.startswith("ROOTS ")]
        assert vector == (data["slots"] if roots is None else roots), (file, mode, denied, vector)
        caps = [("ROW", "all"), ("ONE", "1"), ("DEFAULT", "0")]
        if data[mode]["all"]["total"]:  # Clean Lean controls saturate at one.
            caps.append(("TWO", "2"))
            if roots is not None:
                caps.append(("FOUR", "4"))  # First row issue after three counts.
        for key, cap in caps:
            rows = [s[len(key)+1:] for s in lines if s.startswith(key + " ")]
            assert rows == data[mode][cap]["rows"], (file, mode, denied, cap)
            stats["library rows"] += 1

    def check(stats, file, n, errors, allocation_test=False):
        digest = hashlib.sha256(file.read_bytes()).digest()
        a = lean(file)
        stats["images"] += 1
        assert a.get("buckets") == (0 if n <= 3 else 15 if n <= 29 else 64), (file, a)
        catalog = json.loads(sql(file, "SELECT name,rootpage,type FROM sqlite_schema ORDER BY rowid"))
        names = {r["rootpage"]: r["name"] for r in catalog}
        indexes = {r["rootpage"] for r in catalog if r["type"] == "index"}
        assert a["claims"] == [1, *names]
        for mode, total in zip(MODES, errors):
            ops = json.loads(sql(file, ".explain off", f"EXPLAIN PRAGMA main.{mode}"))
            vector, = [json.loads(op["p4"]) for op in ops
                       if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
            assert a["slots"] == [r for r in vector if r not in indexes]
            assert a["bindings"] == [[names[r], r] for r in vector if r != 1]
            limits = (range(total + 2) if total <= 31 else
                      [0, 1, 2, 3, 4, 29, 30, 31, 99, 100, 101, total-1, total, total+1])
            assert set(a[mode]) == {str(i) for i in limits} | {"all"}
            for cap, rows in oracle_caps(file, mode, [None, *a[mode]]):
                cut = cap != "all" and (int(cap or 0) or 100) < total
                want = {"rows": rows, "total": total, "truncated": cut}
                assert a[mode][cap or "0"] == want, (file, mode, cap)
                stats["shell rows"] += 1

        if allocation_test:
            events = ([(240, 240)] if n >= 4 else []) + ([(1024, 1024)] if n >= 30 else [])
            for mode in MODES:
                library(stats, file, mode, 0, events, a)
            if n in (4, 5, 30, 31):
                denied = 5 if n <= 5 else 31
                b = lean(file, denied)
                assert b["buckets"] == {4: 0, 5: 18, 30: 15, 31: 64}[n]
                assert b["claims"] == a["claims"]
                assert b["bindings"] == [[names[r], r] for r in b["slots"] if r != 1]
                events[-1] = (events[-1][0], 0)
                if n == 5:
                    events.append((288, 288))
                elif n == 31:
                    events.append((1024, 1024))
                for mode in MODES:
                    library(stats, file, mode, denied, events, b)
                    assert b[mode]["2"]["rows"] != a[mode]["2"]["rows"]
                    assert b[mode]["all"]["total"] == a[mode]["all"]["total"]
        assert hashlib.sha256(file.read_bytes()).digest() == digest
        return a

    def tables(names, bad=False):
        # Use equal-width SQL for changing the constraint on disposable
        # copies. This also keeps the large schema b-tree layout stable.
        suffix = " " * 9 if bad else " NOT NULL"
        return "".join(f"CREATE TABLE {t}(id INTEGER PRIMARY KEY,v INTEGER{suffix});"
                       for t in names)

    require_value = "UPDATE sqlite_schema SET sql=replace(sql,'INTEGER         )','INTEGER NOT NULL)');"

    def check_size(case):
        n, bad = case
        stats = Counter()
        label = f"order-{n}-{'nulls' if bad else 'clean'}"
        if n <= 30:
            file = tmp / (label + ".db")
        else:
            names = [f"T_{i}" for i in range(n)]
            ddl = tables(names, bad) + "".join(
                f"INSERT INTO {t} VALUES(7,{'NULL' if bad else i});" for i, t in enumerate(names))
            file = build(label, "NONE", "BEGIN;" + ddl + "COMMIT;",
                         require_value if bad else "", page_size=4096)
        check(stats, file, n, (n, n) if bad else (0, 0), allocation_test=bad)
        return stats

    sizes = (3, 4, 5, 29, 30, 31, 127, 128, 129, 257)
    stats = check_images(((n, bad) for n in sizes for bad in (False, True)), check_size)

    # An insertion into sqlite_master's bucket immediately after the second rebuild.
    names = [f"T_{i}" for i in range(29)] + ["Mix_0"]
    ddl = tables(names, True) + "".join(f"INSERT INTO {t} VALUES(7,NULL);" for t in names)
    check(stats, build("order-collision", "NONE", ddl, require_value, page_size=4096),
          30, (30, 30), allocation_test=True)

    # At most one index per owner. Check counts before row failures and
    # independently rebind the clean mapped copy after roots move.
    names = list("abcd") + [f"T_{i}" for i in range(4, 30)]
    indexes = "CREATE INDEX av ON a(v);CREATE INDEX cv ON c(v);"
    mixed = build("order-30-mixed", "FULL", tables(names, True) +
                  indexes.replace("(v)", "(v) WHERE v>1") +
                  "INSERT INTO a VALUES(7,1);INSERT INTO c VALUES(7,1);INSERT INTO d VALUES(7,NULL);",
                  require_value + "UPDATE sqlite_schema SET sql=replace(sql,' WHERE v>1','');",
                  page_size=4096)
    check(stats, mixed, 30, (3, 5))
    clean = build("order-30-indexed", "FULL", "CREATE TABLE scratch(x);" + tables(names) +
                  indexes + "DROP TABLE scratch;INSERT INTO a VALUES(7,1);INSERT INTO c VALUES(9,2);",
                  page_size=4096)
    before = check(stats, clean, 30, (0, 0))
    moved = tmp / "order-30-rebuilt.db"
    shutil.copyfile(clean, moved)
    sql(moved, "VACUUM")
    after = check(stats, moved, 30, (0, 0))
    assert before["mapped"] and after["mapped"] and before["bindings"] != after["bindings"]

    for label, reason in [("order-index-spelling", "schema hash profile"), ("order-unicode", "schema hash profile"),
                          ("order-spelling", "schema hash profile"), ("order-shared", "secondReference"),
                          ("order-view", "Stop.catalog"), ("autoindex", "declaration")]:
        data = lean(tmp / (label + ".db"))
        assert reason in data.get("logicalStop", data.get("physicalStop", "")), (label, data)
        stats["stops"] += 1

    def check_combined(case):
        file, n, order, bad = case
        stats = Counter()
        digest = hashlib.sha256(file.read_bytes()).digest()
        # Three count errors and n-2 nulls. Full adds four missing
        # entries and one non-unique entry in the complete au tree.
        a = check(stats, file, n, (n + 1, n + 6) if bad else (0, 0))
        legacy = json.loads(subprocess.check_output([LEAN, file], text=True))
        if n == 29:
            assert legacy == {k: v for k, v in a.items() if k not in ("slots", "buckets")}
        else:
            assert legacy.get("logicalStop") == "schema hash order", file
            stats["stops"] += 1

        success = [(240, 240)] + ([(1024, 1024)] if n >= 30 else [])
        delayed = [(240, 0), (288, 288)] + ([(1024, 1024)] if n >= 36 else [])
        schedules = [(0, success, a["buckets"]), (5, delayed, 18 if n < 36 else 64)]
        if n >= 30:
            retry = [(1024, 1024)] if n > 30 else []
            schedules.append((31, [(240, 240), (1024, 0)] + retry, 15 if n == 30 else 64))

        roots = dict(a["bindings"])
        by_root = {r: t for t, r in a["bindings"]}
        for denied, events, buckets in schedules:
            b = lean(file, denied) if denied else a
            assert b["mapped"] and b["claims"] == a["claims"] and b["buckets"] == buckets
            vector = []
            for r in b["slots"]:
                vector.append(r)
                if r != 1:
                    vector.extend(roots[i] for i in reversed(order) if i[0] == by_root[r])
            assert b["bindings"] == [[by_root[r], r] for r in vector if r != 1]
            for mode in MODES:
                library(stats, file, mode, denied, events, b, vector)
                all_rows = b[mode]["all"]["rows"]
                assert sorted(all_rows) == sorted(a[mode]["all"]["rows"])
                for cap, view in b[mode].items():
                    assert view["total"] == a[mode][cap]["total"]
                    assert view["truncated"] == a[mode][cap]["truncated"]
                    assert (view["rows"] == ["ok"]) == (not bad)
                if bad:
                    counts = [f"wrong # of entries in index {i}" for i, _ in b["bindings"]
                              if i in ("av", "cv", "cu")]
                    assert all_rows[:3] == counts
                    if (n, denied) in ((29, 5), (30, 31), (31, 31), (129, 5)):
                        assert b[mode]["1"]["rows"] != a[mode]["1"]["rows"], (file, denied)
        assert hashlib.sha256(file.read_bytes()).digest() == digest
        return stats

    combined = check_images(combined_images(build, tables, require_value), check_combined)
    return dict(stats), dict(combined)


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        assert hashlib.sha256((ORACLE / name).read_bytes()).hexdigest() == digest
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(file, *args):
        proc = subprocess.run(
            [ORACLE / "sqlite3", "-batch", "-bail", "-init", "/dev/null", "-json", file, *args],
            env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)},
            text=True, check=True, capture_output=True)
        # A failed .open can fall back to an empty database and still exit zero.
        assert not proc.stderr, (file, proc.stderr)
        return proc.stdout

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

    def oracle_caps(file, mode, caps):
        # Share the shell for one image and mode, but load a fresh writable
        # schema for every cap. A bare separator line cannot occur in JSON.
        assert caps and len(set(caps)) == len(caps), (file, mode, caps)
        reopen = f".open {file.absolute().as_uri()}?mode=rw"
        args = []
        for cap in caps:
            if args:
                args.extend((".print ---", reopen))
            limit = "2147483647" if cap == "all" else cap
            argument = "" if cap in (None, "default") else f"({limit})"
            args.append(f"PRAGMA {mode}{argument}")
        results = sql(file, *args).split("\n---\n")
        assert len(results) == len(caps), (file, mode, caps)
        for cap, result in zip(caps, results):
            yield cap, [row[mode] for row in json.loads(result)]

    def oracle(file, mode, cap):
        (_, rows), = oracle_caps(file, mode, [cap])
        return rows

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
            for cap, rows in oracle_caps(file, mode, data[mode]):
                view = data[mode][cap]
                truncated = cap != "all" and (int(cap) or 100) < n
                want = {"rows": rows, "total": n, "truncated": truncated}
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
    original = comparisons
    order_controls(build, sql, oracle, inspect)
    resize, combined = resize_controls(tmp, build, sql, oracle_caps)
    observations = map_controls(build, sql, oracle_caps)
    rootless = rootless_controls(tmp, build, sql, oracle_caps)
    hashes = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in tmp.glob("*.db")}
    pins = Path(__file__).with_name("fixtures.sha256").read_text().splitlines()
    assert hashes == {name: digest for digest, name in map(str.split, pins)}, hashes
    print(f"{comparisons - original} ordered comparisons on 19 table-order images, "
          "7 logical stops, 2 physical stops and 28 resource stops passed")
    print(f"{original} ordered comparisons on 7 admitted images, "
          "6 logical stops, 1 ownership stop and 14 resource stops passed")
    print("Schema hash resize controls passed", resize)
    print("Combined table and index order controls passed", combined)
    print("Rootless controls passed", rootless)
    print(f"{observations} SQLite row assertions and 18 strict pointer-map controls passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
