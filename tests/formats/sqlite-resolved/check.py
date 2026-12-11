"""Compare checked projections with SQLite on immutable disposable fixtures."""
import copy
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
ORACLE = ROOT / "corpus/elf/sqlite" / platform.machine()
LEAN = ROOT / ".lake/build/bin/sqlite-resolved-regression"
SOURCE = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
TABLE = 'CREATE TABLE "t"("v" INT, "id" INTEGER PRIMARY KEY, "w" INTEGER, "note" BLOB) STRICT;'
INDEX = 'CREATE INDEX "tv" ON "t"("v");'


def unique_controls(build, query, metadata):
    """Bind declarations even when entries disagree. SQL rows here come only from SQLite."""
    auto = "sqlite_autoindex_t_1"
    plain = 'CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "v" INT, "w" INTEGER) STRICT'
    owner = plain.replace(') STRICT', ', UNIQUE("v")) STRICT')
    explicit = 'CREATE INDEX "z" ON "t"("w");'
    rows = 'INSERT INTO t VALUES(-9,10,20),(41,11,21),(57,NULL,NULL),(99,NULL,NULL);'
    stats = {"bindings": 0, "reference reports": 0, "refusals": 0}

    def probe(file, obs):
        return json.loads(subprocess.check_output(
            [LEAN, "--unique", file], input=json.dumps(obs) + "\n", text=True))

    def bound(file, positions, quick=(), full=(), records=4):
        digest = hashlib.sha256(file.read_bytes()).digest()
        obs, expected = metadata(file)
        table, = query(file, "SELECT rootpage,sql FROM sqlite_schema WHERE type='table'")
        indexes = {item["name"]: item for item in expected[1:]}
        actual = probe(file, obs)
        assert actual == {"ownerRoot": table["rootpage"], "ownerSQL": table["sql"],
                          "automatic": indexes[auto], "explicit": indexes.get("z"),
                          "records": records}, (file.name, actual)
        assert actual["automatic"]["positions"] == positions
        stats["bindings"] += 1
        for mode, errors in [("quick_check", quick), ("integrity_check", full)]:
            for limit in (None, 0, 1, 2, 3, 2147483647):
                arg = "" if limit is None else f"({limit})"
                result = [r[mode] for r in query(file, f"PRAGMA {mode}{arg}")]
                assert result == (list(errors[:limit or 100]) or ["ok"]), (file.name, mode, result)
                stats["reference reports"] += 1
        assert hashlib.sha256(file.read_bytes()).digest() == digest
        return obs

    def refuse(file, reason, obs=()):
        result = probe(file, obs)
        assert set(result) == {"stop"} and result["stop"].split(".")[-1] == reason, (file.name, result)
        stats["refusals"] += 1

    def fixture(label, ddl=owner, extra="", change="", mode="NONE", data=rows):
        return build("unique-" + label, ddl + ";" + extra + data, mode, change)

    stock = fixture("stock")
    original = bound(stock, [1])
    missing = [f"row {i} missing from index {auto}" for i in (1, 2)]
    switched = fixture("key", change="""UPDATE sqlite_schema SET
        sql=replace(sql,'UNIQUE("v")','UNIQUE("w")') WHERE name='t';""")
    changed = bound(switched, [2], full=missing)
    assert original[0]["catalog"] == changed[0]["catalog"]
    assert stock.read_bytes()[512:] == switched.read_bytes()[512:]

    # A complete, conventional root need not contain a correct population.
    rewrite = (f"UPDATE sqlite_schema SET sql='{owner}' WHERE name='t';"
               f"UPDATE sqlite_schema SET name='{auto}',sql=NULL WHERE name='q';")
    short = fixture("short", plain, 'CREATE INDEX q ON t(v) WHERE id>41;', rewrite)
    counts = ["wrong # of entries in index " + auto]
    bound(short, [1], counts, counts + missing, records=2)
    dup = fixture("duplicate-key", plain, 'CREATE INDEX q ON t(v);', rewrite,
                  data=rows.replace('41,11,21', '41,10,21'))
    bound(dup, [1], full=["non-unique entry in index " + auto])

    composite = owner.replace('UNIQUE("v")', 'UNIQUE("w", "v")')
    bound(fixture("composite", composite, mode="FULL"), [2, 1])
    bound(fixture("implicit-rowid", owner.replace(' PRIMARY KEY', '')), [1])
    both = fixture("both", extra=explicit)
    obs = bound(both, [1])
    mapped = fixture("rebound", extra=explicit, mode="FULL")
    moved = bound(mapped, [1])
    assert moved[0]["catalog"][3] != obs[0]["catalog"][3]
    assert moved[1]["terms"] == obs[1]["terms"] and moved[1]["catalog"][3] != obs[1]["catalog"][3]
    refuse(mapped, "companion", obs)
    late = fixture("late", extra=explicit.replace("CREATE INDEX", "CREATE UNIQUE INDEX"),
                   change=f"UPDATE sqlite_schema SET rowid=5 WHERE name='{auto}';", mode="FULL")
    rebound = bound(late, [1])
    assert [o["summary"][3] for o in rebound] == ["c", "u"]
    refuse(both, "companion")
    refuse(stock, "companion", obs)
    refuse(late, "companion", obs)
    forged = copy.deepcopy(obs)
    forged[1]["terms"][0][2:4] = [1, "v"]
    refuse(both, "companion", forged)

    for tag, patch, reason in [
        ("owner", "tbl_name='other'", "automatic"),
        ("slot", "name='sqlite_autoindex_t_2'", "automatic"),
        ("case", "name='sqlite_autoindex_T_1'", "automatic"),
        ("blank", "sql=''", "automatic"),
        ("sql", "sql='CREATE INDEX q ON t(v)'", "automatic"),
        ("early", "rowid=-1", "declaration"),
        ("root", "rootpage=2", "physical"),
        ("outside", "rootpage=99", "physical"),
    ]:
        refuse(fixture(tag, change=f"UPDATE sqlite_schema SET {patch} WHERE name='{auto}';"), reason)
    # Both pages still have a single claim, but their tree families disagree.
    refuse(fixture("family", change="UPDATE sqlite_schema SET rootpage=5-rootpage;"), "automatic")
    refuse(fixture("ambiguous", change="""UPDATE sqlite_schema SET
                   sql=replace(sql,'"w" INTEGER','"V" INTEGER') WHERE name='t';"""), "declaration")
    # A missing slot with no unclaimed pages, and two NULL records with distinct roots.
    refuse(fixture("missing", plain, change=f"UPDATE sqlite_schema SET sql='{owner}' WHERE name='t';"),
           "catalog")
    refuse(fixture("duplicate-row", extra=explicit, change=
                   f"UPDATE sqlite_schema SET name='{auto}',sql=NULL WHERE name='z';"), "companion")
    refuse(fixture("extra", extra=explicit + 'CREATE INDEX "q" ON "t"("v");'), "catalog")
    for tag, ddl in [
        ("pk", plain.replace("INTEGER PRIMARY KEY", "INT PRIMARY KEY")),
        ("pk-and-unique", owner.replace("INTEGER PRIMARY KEY", "INT PRIMARY KEY")),
        ("replace", owner.replace('UNIQUE("v")', 'UNIQUE("v") ON CONFLICT REPLACE')),
        ("abort", owner.replace('UNIQUE("v")', 'UNIQUE("v") ON CONFLICT ABORT')),
        ("coalesced", owner.replace('UNIQUE("v")', 'UNIQUE("v"), UNIQUE("v" DESC)')),
        ("two", owner.replace('UNIQUE("v")', 'UNIQUE("v"), UNIQUE("w")')),
        ("repeated", owner.replace('UNIQUE("v")', 'UNIQUE("v", "v")')),
        ("desc", owner.replace('UNIQUE("v")', 'UNIQUE("v" DESC)')),
        ("collate", owner.replace('UNIQUE("v")', 'UNIQUE("v" COLLATE NOCASE)')),
        ("not-null", owner.replace('"v" INT', '"v" INT NOT NULL')),
        ("text", owner.replace('"v" INT', '"v" TEXT')),
        ("alias", owner.replace('UNIQUE("v")', 'UNIQUE("id")')),
        ("inline", plain.replace('"v" INT', '"v" INT UNIQUE')),
    ]:
        refuse(fixture(tag, ddl, data=""), "declaration")
    return stats


def paired_controls(build, query, sql, metadata):
    """Compare exact ordered reports on the same bound pair in both catalog placements."""
    auto = "sqlite_autoindex_t_1"
    order = ["z", auto]
    plain = 'CREATE TABLE "t"("id" INTEGER PRIMARY KEY, "v" INT, "w" INTEGER) STRICT'
    owner = plain.replace(') STRICT', ', UNIQUE("v")) STRICT')
    rows = 'INSERT INTO t VALUES(-9,10,20),(41,11,21),(57,NULL,NULL),(99,NULL,NULL);'
    counts = ["wrong # of entries in index " + i for i in order]
    stats = {"images": 0, "ordered comparisons": 0, "checker stops": 0}

    def missing(n):
        return [f"row {k} missing from index {i}" for k in range(1, n + 1) for i in order]

    def probe(file):
        obs, items = metadata(file)
        companion, = [o for o in obs if o["summary"][3] == "c"]
        data = subprocess.check_output([LEAN, "--paired", file], input=json.dumps([companion]), text=True)
        return json.loads(data), {item["name"]: item["root"] for item in items}

    def check(file, quick, full):
        digest = hashlib.sha256(file.read_bytes()).digest()
        data, roots = probe(file)
        assert "stop" not in data, (file, data)
        assert data["claims"] == [1, *roots.values()], file
        assert data["owner"] == roots["t"] and data["indexes"] == [[i, roots[i]] for i in order], file
        for mode, errors in [("quick_check", quick), ("integrity_check", full)]:
            ops = json.loads(sql(file, ".explain off", "EXPLAIN PRAGMA main." + mode))
            vector, = [json.loads(op["p4"]) for op in ops if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
            assert vector == [data["owner"], *(root for _, root in data["indexes"]), 1], (file, mode, vector)
            total = len(errors)
            caps = list(range(8)) + ([] if total < 8 else [99, 100, 101, total - 1, total, total + 1])
            assert set(data[mode]) == {"all", "default", *map(str, caps)}, (file, mode)
            for key in ["1", "2", "3", "4", "5", "6", "7", "0", "default", "all", *map(str, caps[8:])]:
                cap = 2147483647 if key == "all" else 100 if key == "default" else int(key)
                arg = "" if key == "default" else f"({cap})"
                rows = [r[mode] for r in query(file, f"PRAGMA main.{mode}{arg}")]
                expected = errors[:cap or 100] or ["ok"]
                assert rows == expected, (file.name, mode, key, rows, expected)
                view = {"rows": rows, "total": total, "truncated": (cap or 100) < total}
                assert data[mode][key] == view, (file.name, mode, key, data[mode][key], view)
                stats["ordered comparisons"] += 1
        assert hashlib.sha256(file.read_bytes()).digest() == digest
        stats["images"] += 1
        return data

    def pair(tag, ddl, change="", quick=(), full=(), mode="NONE"):
        file = build("paired-" + tag, ddl, mode, change)
        before = check(file, list(quick), list(full))
        late = file.with_name(file.stem + "-late.db")
        shutil.copyfile(file, late)
        sql(late, ".dbconfig defensive off",
            f"PRAGMA writable_schema=ON; UPDATE sqlite_schema SET rowid=7 WHERE name='{auto}';")
        after = check(late, list(quick), list(full))
        # Only catalog order changes. Every non-schema page, projected
        # name/root pair and observation must be identical.
        assert file.read_bytes()[512:] == late.read_bytes()[512:]
        claims = before.pop("claims")
        assert after.pop("claims") == [claims[0], claims[1], claims[3], claims[2]]
        assert before == after
        return file

    for unique in (False, True):
        tag = "unique" if unique else "ordinary"
        explicit = f'CREATE {"UNIQUE " if unique else ""}INDEX "z" ON "t"("w")'
        ddl = owner + ";" + explicit + ";" + rows
        clean = pair(tag + "-clean", ddl)
        # Both declarations change columns, neither tree changes its entries.
        stale = pair(tag + "-stale", ddl, """UPDATE sqlite_schema
            SET sql=replace(sql,'UNIQUE("v")','UNIQUE("w")') WHERE name='t';
            UPDATE sqlite_schema SET sql=replace(sql,'("w")','("v")') WHERE name='z';""",
            full=missing(2))
        assert clean.read_bytes()[512:] == stale.read_bytes()[512:]
        rewrite = (f"UPDATE sqlite_schema SET sql='{owner}' WHERE name='t';"
                   f"UPDATE sqlite_schema SET name='{auto}', sql=NULL WHERE name='q';"
                   f"UPDATE sqlite_schema SET sql='{explicit}' WHERE name='z';")
        short = 'CREATE INDEX q ON t(v) WHERE id>41; CREATE INDEX z ON t(w) WHERE id>41;'
        pair(tag + "-short", plain + ";" + short + rows, rewrite, counts, counts + missing(2))
        dup = 'CREATE INDEX q ON t(v); CREATE INDEX z ON t(w);'
        repeated = rows.replace("41,11,21", "41,10,20")
        errors = ["non-unique entry in index " + i for i in (order if unique else [auto])]
        pair(tag + "-duplicate", plain + ";" + dup + repeated, rewrite, full=errors)
        if not unique:
            continue
        # Insert z first to rule out descending numeric root order.
        flipped = 'CREATE INDEX z ON t(w) WHERE id>41; CREATE INDEX q ON t(v) WHERE id>41;'
        f = build("paired-flipped", plain + ";" + flipped + rows, "FULL", rewrite)
        assert check(f, counts, counts + missing(2))["indexes"] == [["z", 4], [auto, 5]]
        pair("composite", ddl.replace('UNIQUE("v")', 'UNIQUE("w", "v")'), mode="FULL")
        # The shared error on row 2 comes after full-only errors on row 1.
        mixed = plain.replace(') STRICT', ', "k" INT) STRICT') + ";" + short
        mixed += "INSERT INTO t VALUES(-9,10,20,1),(41,11,21,NULL);"
        required = rewrite.replace(', UNIQUE("v")', ', "k" INT NOT NULL, UNIQUE("v")')
        null = ["NULL value in t.k"]
        pair("mixed", mixed, required, counts + null, counts + missing(1) + null + missing(2)[2:])
        large = plain + ";" + short.replace("id>41", "id>53") + """
            WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<53)
            INSERT INTO t SELECT i,i,2*i FROM r;"""
        pair("large", large, rewrite, counts, counts + missing(53))
        # Successful bindings can still hit a projection or producer stop.
        shape = build("paired-shape", ddl.replace('UNIQUE("v")', 'UNIQUE("v", "w")'),
                      change=f"UPDATE sqlite_schema SET sql='{owner}' WHERE name='t';")
        wrong = build("paired-type", owner.replace(', UNIQUE', ', "k" ANY, UNIQUE') + ";" +
                      explicit + "; INSERT INTO t VALUES(7,1,2,1.5);",
                      change="""UPDATE sqlite_schema SET sql=replace(sql,'"k" ANY','"k" INT');""")
        for file, reason in [(shape, "index shape, keys or order"), (wrong, "CHECK expression")]:
            result, _ = probe(file)
            assert reason in result.get("stop", ""), (file, result)
            stats["checker stops"] += 1
    return stats


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        assert hashlib.sha256((ORACLE / name).read_bytes()).hexdigest() == digest
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(file, *args):
        return subprocess.check_output(
            [ORACLE / "sqlite3", "-batch", "-bail", "-init", "/dev/null", "-json", file, *args],
            env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)}, text=True)

    assert SOURCE in sql(":memory:", "SELECT sqlite_source_id()")

    def query(file, statement):
        return json.loads(sql(file, statement) or "[]")

    def build(name, ddl, mode="NONE", change=""):
        file = tmp / (name + ".db")
        sql(file, f"PRAGMA page_size=512; PRAGMA auto_vacuum={mode};" + ddl)
        if change:
            sql(file, ".dbconfig defensive off", "PRAGMA writable_schema=ON;" + change)
        return file

    def metadata(file):
        observations, expected = [], []
        for r in query(file, "SELECT type,name,tbl_name,rootpage,sql FROM sqlite_schema ORDER BY rowid"):
            name, owner = r["name"], r["tbl_name"]
            item = {"name": name, "root": r["rootpage"]}
            if r["type"] == "table":
                cols = query(file, f'PRAGMA table_xinfo("{name}")')
                item.update(columns=[c["name"] for c in cols],
                            alias=next((c["cid"] for c in cols if c["pk"]), None),
                            required=[c["cid"] for c in cols if c["notnull"]],
                            integer=[c["cid"] for c in cols if c["type"] in ("INT", "INTEGER")])
            elif r["type"] == "index":
                summary, = [i for i in query(file, f'PRAGMA index_list("{owner}")') if i["name"] == name]
                terms = query(file, f'PRAGMA index_xinfo("{name}")')
                observations.append({
                    "catalog": [r["type"], name, owner, r["rootpage"], r["sql"]],
                    "summary": [owner, name, summary["unique"], summary["origin"], summary["partial"]],
                    "terms": [[name, c["seqno"], c["cid"], c["name"], c["desc"], c["coll"], c["key"]]
                              for c in terms],
                })
                item.update(owner=owner, positions=[c["cid"] for c in terms if c["key"]],
                            unique=bool(summary["unique"]))
            expected.append(item)
        return observations, expected

    counts = {"comparisons": 0, "checked": 0, "refusals": 0}

    def run(file, observations):
        return json.loads(subprocess.check_output(
            [LEAN, file], input=json.dumps(observations) + "\n", text=True))

    def passed(file, quick=(), full=()):
        obs, expected = metadata(file)
        data = run(file, obs[::-1])
        assert data.get("bindings") == expected, (file.name, data, expected)
        counts["checked"] += 1
        for mode, messages in [("quick_check", quick), ("integrity_check", full)]:
            assert data[mode]["all"] == (list(messages) or ["ok"]), (file.name, data)
            assert set(data[mode]) == {"all", "0", "1", "2", "3"}
            for cap, rows in data[mode].items():
                n = 2147483647 if cap == "all" else int(cap)
                assert rows == [r[mode] for r in query(file, f"PRAGMA {mode}({n})")], (file.name, mode, cap)
                counts["comparisons"] += 1
        return data

    def refused(file, why, obs=None):
        data = run(file, metadata(file)[0] if obs is None else obs)
        assert set(data) == {"stop"} and why in data["stop"], (file.name, data, why)
        counts["refusals"] += 1

    packed = tmp / "strict.db"
    shutil.copyfile(ROOT / "Silmaril/Formats/Sqlite/Schema/LeafCatalog/data/strict.db", packed)
    passed(packed)
    populate = """
        WITH RECURSIVE r(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM r WHERE i<110)
        INSERT INTO t SELECT 100000000000000000+i, i*7, i,
                             CASE i WHEN 1 THEN zeroblob(1200) END FROM r;"""
    terms = ", ".join(['"v"'] * 14)
    wide = build("wide", TABLE + f'CREATE INDEX "wide" ON "t"({terms});' + populate, "FULL")
    w = passed(wide)
    assert w["mapped"] and w["interior"] and w["overflow"] > 110

    other = 'CREATE TABLE "u"("v" INTEGER NOT NULL) STRICT; CREATE INDEX "uv" ON "u"("v");'
    unique = 'CREATE UNIQUE INDEX "tv" ON "t"("v", "w");'
    rows = 'INSERT INTO t VALUES(NULL,-9,1,NULL),(NULL,1,1,NULL),(1,2,1,NULL); INSERT INTO u VALUES(9);'
    one = build("one", TABLE + unique + other + rows, "INCREMENTAL")
    two = build("two", other + TABLE + unique + rows, "INCREMENTAL")
    passed(one)
    passed(two)
    obs, _ = metadata(one)
    refused(two, "Refusal.observation ", obs)
    refused(one, "Refusal.observation ", obs[1:])
    refused(one, "Refusal.observation ", obs + [obs[0]])
    refused(packed, "Refusal.observations", obs)

    # A real stock rebuild renumbers roots. Bind each immutable image
    # independently. Old metadata cannot authorize the new root.
    source = build("before", "CREATE TABLE scratch(x);" + TABLE + INDEX +
                   "INSERT INTO t VALUES(1,7,2,NULL); DROP TABLE scratch;")
    rebuilt = tmp / "after.db"
    sql(source, "VACUUM INTO '" + str(rebuilt).replace("'", "''") + "';")
    before, after = passed(source), passed(rebuilt)
    assert before["bindings"][1]["root"] != after["bindings"][1]["root"]
    refused(rebuilt, "Refusal.observation ", metadata(source)[0])

    # Valid-looking xinfo for a different column or uniqueness must fail
    # regeneration even when the metadata resolver can describe it exactly.
    for field, pos, new, why in [
        ("catalog", 3, 5, "observation"), ("catalog", 2, "u", "observation"),
        ("catalog", 4, INDEX[:-1], "observation"), ("summary", 0, "u", "metadata"),
        ("summary", 2, 0, "syntax"), ("summary", 4, 1, "metadata"),
    ]:
        bad = copy.deepcopy(obs)
        bad[0][field][pos] = new
        refused(one, "Refusal." + why, bad)
    for field, new, why in [(4, 1, "syntax"), (5, "NOCASE", "syntax"), (3, "w", "metadata")]:
        bad = copy.deepcopy(obs)
        bad[0]["terms"][0][field] = new
        refused(one, "Refusal." + why, bad)
    bad = copy.deepcopy(obs)
    bad[0]["terms"][0][2:4] = [2, "w"]
    refused(one, "Refusal.syntax", bad)
    bad = copy.deepcopy(obs)
    bad[0]["terms"].pop()
    refused(one, "Refusal.metadata", bad)

    # Name, root, SQL and PRAGMA observations agree. The stored index
    # still reflects the old declaration, which only full checking sees.
    missing = build("missing", TABLE + INDEX + "INSERT INTO t VALUES(1,7,2,NULL),(3,14,4,NULL);",
                    "FULL", """UPDATE sqlite_schema SET sql='CREATE INDEX "tv" ON "t"("w")'
                               WHERE name='tv';""")
    passed(missing, [], ["row 1 missing from index tv", "row 2 missing from index tv"])
    null = build("null", TABLE + "INSERT INTO t VALUES(NULL,1,2,NULL);",
                 change="""UPDATE sqlite_schema SET sql=replace(sql,'"v" INT','"v" INT NOT NULL');""")
    passed(null, ["NULL value in t.v"], ["NULL value in t.v"])

    for name, ddl, why in [
        ("predicate", INDEX[:-1] + ' WHERE "v" > 0', "metadata"),
        ("expression", 'CREATE INDEX "tv" ON "t"("v"+1)', "metadata"),
        ("desc", 'CREATE INDEX "tv" ON "t"("v" DESC)', "syntax"),
        ("collation", 'CREATE INDEX "tv" ON "t"("v" COLLATE NOCASE)', "syntax"),
        ("blob", 'CREATE INDEX "tv" ON "t"("note")', "syntax"),
        ("unquoted", 'CREATE INDEX tv ON t(v)', "syntax"),
    ]:
        refused(build(name, TABLE + ddl), "Refusal." + why)
    refused(build("dynamic", "CREATE TABLE t(x INT)"), "Refusal.declaration")
    refused(build("generated", 'CREATE TABLE "t"("x" INT, "y" INT AS ("x")) STRICT'), "Refusal.declaration")
    refused(build("automatic", 'CREATE TABLE "t"("x" INT UNIQUE) STRICT'), "Refusal.declaration")
    refused(build("view", TABLE + "CREATE VIEW v AS SELECT * FROM t"), "Stop.catalog")
    wrong_type = build("wrong-type", 'CREATE TABLE "t"("v" ANY) STRICT; INSERT INTO t VALUES(1.5);',
                       change="""UPDATE sqlite_schema SET sql=replace(sql,'ANY','INT');""")
    assert query(wrong_type, "PRAGMA integrity_check") != [{"integrity_check": "ok"}]
    refused(wrong_type, "CHECK expression")

    automatic = unique_controls(build, query, metadata)
    paired = paired_controls(build, query, sql, metadata)
    hashes = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in tmp.glob("*.db")}
    pins = Path(__file__).with_name("fixtures.sha256").read_text().splitlines()
    assert hashes == {name: digest for digest, name in map(str.split, pins)}, hashes
    print("Resolved integrity controls passed", counts)
    print("UNIQUE declaration controls passed", automatic)
    print("Paired integrity controls passed", paired)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
