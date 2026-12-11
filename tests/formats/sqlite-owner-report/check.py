"""Test caller-supplied owner schedules against a fresh pinned SQLite main schema."""
import copy
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "sqlite-clustered-report/check.py"))
ORACLE, sha = BASE["ORACLE"], BASE["digest"]
LEAN = BASE["ROOT"] / ".lake/build/bin/sqlite-owner-report-regression"
DDL = {"r": 'CREATE TABLE "r"("x" INTEGER NOT NULL) STRICT;',
       "t": BASE["DDL"] + ";", "ix": 'CREATE INDEX "ix" ON "r"("x");'}
COUNT = "wrong # of entries in index ix"


def compare(tmp, verify_steps=None):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        pin, name = line.split()
        assert sha(ORACLE / name) == pin
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(f, *args, write=False):
        cmd = [ORACLE/"sqlite3", "-init", "/dev/null", "-batch", "-bail", "-json"]
        if not write:
            cmd.append("-readonly")
        result = subprocess.check_output([*cmd, f, *args], text=True, cwd=tmp,
                    env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)})
        return json.loads(result or "[]")

    version, = sql(":memory:", "SELECT sqlite_source_id() AS id", write=True)
    assert version["id"].endswith(BASE["SOURCE"])
    stats = {"completed": 0, "comparisons": 0, "stops": 0, "leaf comparisons": 0,
             "leaf stops": 0, "target comparisons": 0, "target stops": 0, "outside reference only": 0,
             "tree comparisons": 0, "tree stops": 0, "tree reference only": 0,
             "physical projections": 0}
    pins = {n: h for h, n in map(str.split, (HERE / "fixtures.sha256").read_text().splitlines())}

    def create(name, ddl, page_size=512):
        file = tmp / name
        sql(file, f"PRAGMA page_size={page_size}; PRAGMA auto_vacuum=none;" + ddl, write=True)
        return file

    def ix(f, pos, name="ix", owner="r"):
        item, = [r for r in sql(f, f'PRAGMA main.index_list("{owner}")') if r["name"] == name]
        terms = sql(f, f'PRAGMA main.index_xinfo("{name}")')
        return {"pos": pos, "summary": [owner, name, item["unique"], item["origin"], item["partial"]],
                "terms": [[name, *(r[k] for k in ("seqno", "cid", "name", "desc", "coll", "key"))]
                          for r in terms]}

    def rowid(pos, *indexes):
        return {"pos": pos, "names": [], "indexes": list(indexes)}

    def primary(pos):
        return {"pos": pos, "names": ["t", "a", "v", "b"], "indexes": []}

    def reference(f, mode, cap):
        suffix = "" if cap == "default" else f"({2147483647 if cap == 'all' else cap})"
        return [r[mode] for r in sql(f, "PRAGMA main." + mode + suffix)]

    def roots_for(f, mode):
        ops = sql(f, ".explain off", "EXPLAIN PRAGMA main." + mode)
        vector, = [json.loads(op["p4"]) for op in ops if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
        return vector

    def check(f, hints, stop=None):
        pin = sha(f)
        observed = json.loads(subprocess.check_output([LEAN, f], text=True, input=json.dumps(hints)))
        if stop:
            assert set(observed) == {"stop"} and stop in observed["stop"], (f.name, observed)
            stats["stops"] += 1
        else:
            assert "stop" not in observed, (f.name, observed)
            for mode in BASE["MODES"]:
                vector = roots_for(f, mode)
                assert observed["roots"] == vector, (f.name, mode, vector)
                complete = reference(f, mode, "all")
                # These completed reports have logical issues only.
                total = 0 if complete == ["ok"] else len(complete)
                caps = list(range(10)) + ([99, 100, 101, total-1, total, total+1] if total > 100 else [])
                assert set(observed[mode]) == {"default", "all", *map(str, caps)}
                for cap, (rows, meta) in observed[mode].items():
                    limit = total if cap == "all" else 100 if cap in ("default", "0") else int(cap)
                    assert rows == reference(f, mode, cap) == (complete[:limit] or ["ok"]), (f.name, mode, cap)
                    assert meta == [total, total > limit], (f.name, mode, cap)
                    stats["comparisons"] += 1
            stats["completed"] += 1
        assert sha(f) == pin
        return observed

    def target(f, pos, hints, stop=None):
        before = sha(f)
        result = json.loads(subprocess.check_output(
            [LEAN, "--target", f, str(pos)], text=True, input=json.dumps(hints)))
        assert before == sha(f)
        if stop:
            assert set(result) == {"stop"} and stop in result["stop"], (f.name, result)
            stats["target stops"] += 1
        else:
            assert "stop" not in result, (f.name, result)
            for mode in BASE["MODES"]:
                assert set(result[mode]) == {"default", "all", *map(str, range(10))}
                full = reference(f, mode, "all")
                # One database header, one line per physical issue.
                physical = full[0].splitlines()[1:]
                assert len(physical) == len(result["cells"]) > 0
                total = len(physical) + len(full) - 1
                for cap, (rows, atoms) in result[mode].items():
                    limit = total if cap == "all" else 100 if cap in ("default", "0") else int(cap)
                    assert rows == reference(f, mode, cap), (f.name, mode, cap, rows)
                    assert atoms == min(limit, total), (f.name, mode, cap, atoms)
                    stats["target comparisons"] += 1
        return result

    def leaf(f, template, pos, hints, stop=None):
        before = sha(f), sha(template)
        result = json.loads(subprocess.check_output(
            [LEAN, "--leaf", f, template, str(pos)], text=True, input=json.dumps(hints)))
        assert before == (sha(f), sha(template))
        if stop:
            assert set(result) == {"stop"} and stop in result["stop"], (f.name, result)
            stats["leaf stops"] += 1
        # A foreign template is a catalog stop. Its stale role candidates
        # instead fail the target's declaration check.
        if stop == "Stop.catalog":
            target(f, pos, hints, "Stop.declaration")
        else:
            assert result == target(f, pos, hints, stop)
            if not stop:
                stats["leaf comparisons"] += sum(len(result[mode]) for mode in BASE["MODES"])
        return result

    for names in (("r", "t", "ix"), ("t", "r", "ix")):
        label = "-".join(names)
        stock = create(label + "-clean", "".join(DDL[k] for k in names) +
                       "INSERT INTO r(rowid,x) VALUES(11,0),(22,10); INSERT INTO t VALUES(0,5,0),(0,5,1);")
        two = stock.read_bytes()
        sql(stock, "INSERT INTO r(rowid,x) VALUES(33,1)", write=True)
        assert sha(stock) == pins[stock.name]
        r, t = names.index("r"), names.index("t")
        owners = {"r": rowid(r, ix(stock, 2)), "t": primary(t)}
        order = names[:2][::-1]
        hints = [owners[k] for k in order]
        clean = check(stock, hints)
        assert clean["integrity_check"]["all"] == [["ok"], [0, False]]

        ra, ta = 512 * (r+1), 512 * (t+1)
        raw = bytearray(stock.read_bytes())
        raw[1536:] = two[1536:]  # the original two-entry index
        assert raw[ta+500:ta+506] == bytes.fromhex("050409080105")
        raw[ta+502:ta+504] = b"\0\0"
        off = ra + int.from_bytes(raw[ra+12:ra+14], "big")
        assert raw[off:off+4] == bytes.fromhex("02210209")
        raw[off+3] = 0
        logical = tmp / (label + "-logical")
        logical.write_bytes(raw)
        assert sha(logical) == pins[logical.name]
        data = check(logical, hints)
        groups = dict(zip(order, data["groups"], strict=True))
        assert groups["r"] == {"counts": [COUNT], "rows": ["NULL value in r.x", "row 3 missing from index ix"]}
        assert groups["t"] == {"counts": [], "rows": [BASE["ERROR"], "NULL value in t.a", "NULL value in t.b"]}
        assert data["integrity_check"]["1"] == [[COUNT], [6, True]]
        assert data["quick_check"]["1"] == [[COUNT], [4, True]]

        # Reversing rowid cell pointers produces two physical atoms.
        # SQLite groups them in one SQL row. No Snapshot reaches the model.
        raw[ra+8:ra+10], raw[ra+12:ra+14] = raw[ra+12:ra+14], raw[ra+8:ra+10]
        physical = tmp / (label + "-physical")
        physical.write_bytes(raw)
        assert sha(physical) == pins[physical.name]
        check(physical, hints, f"WholeImage.Stop.layout {r+2}")
        header = "*** in database main ***\n"
        prefix = f"Tree {r+2} page {r+2} cell "
        one = header + prefix + "1: Rowid 22 out of order"
        both = one + "\n" + prefix + "0: Rowid 33 out of order"
        leaf(stock, stock, r, hints, "strictReadSucceeded")
        leaf(physical, stock, t, hints, "WholeImage.Stop.layout")
        result = leaf(physical, stock, r, hints)
        assert (result["root"], result["ids"], result["cells"]) == (r+2, [33, 22, 11], [1, 0])
        for mode in BASE["MODES"]:
            assert roots_for(physical, mode) == clean["roots"]
            assert result[mode]["1"] == [[one], 1]
            assert result[mode]["2"] == [[both], 2]
            assert result[mode]["3"] == [[both, COUNT], 3]
            tail = {"r": ["NULL value in r.x"], "t": ["NULL value in t.a", "NULL value in t.b"]}
            if mode == "integrity_check":
                tail["r"].append("row 1 missing from index ix")
                tail["t"].insert(0, BASE["ERROR"])
            expected = [both, COUNT] + tail[order[0]] + tail[order[1]]
            assert result[mode]["all"] == [expected, len(expected)+1]

        assert ix(physical, 2) == owners["r"]["indexes"][0]
        target(physical, r, hints[::-1], "Stop.schedule")
        target(physical, r, hints + [primary(t)], "Stop.coverage")
        target(physical, r, [rowid(r), primary(t)], "Stop.coverage")
        target(physical, r, [primary(r), primary(t)], "Stop.declaration")
        target(physical, 3, hints, "Stop.catalog")
        wrong = copy.deepcopy(hints)
        wrong[order.index("r")]["indexes"][0]["summary"][0] = "t"
        target(physical, r, wrong, "Stop.declaration")

        # Only the target catalog changes. Stale index metadata fails.
        # Fresh metadata must use the new column name in the logical tail.
        renamed = tmp / (label + "-renamed")
        assert raw[:512].count(b'"x"') == 2
        renamed.write_bytes(raw[:512].replace(b'"x"', b'"y"') + raw[512:])
        assert sha(renamed) == pins[renamed.name]
        leaf(renamed, stock, r, hints, "Stop.catalog")
        fresh = copy.deepcopy(hints)
        fresh[order.index("r")] = rowid(r, ix(renamed, 2))
        changed = target(renamed, r, fresh)
        for mode in BASE["MODES"]:
            assert changed[mode]["all"][0] == [
                x.replace("NULL value in r.x", "NULL value in r.y") for x in result[mode]["all"][0]]

        # The first strict failure can hide a duplicate or absent later
        # root. Neither altered catalog may yield a complete observation.
        marker = b'\x04CREATE INDEX "ix"'
        assert raw[:512].count(marker) == 1
        for root, why in ((t+2, "Stop.ownership"), (5, "Stop.assembly")):
            invalid = tmp / (label + "-root-" + str(root))
            invalid.write_bytes(raw[:512].replace(marker, bytes([root]) + marker[1:]) + raw[512:])
            target(invalid, r, hints, why)

        # Same roots and declarations except for the clustered non-key column.
        other = create(label + "-other", "".join(DDL[k].replace('"v"', '"z"') for k in names))
        altered = copy.deepcopy(hints)
        altered[order.index("t")]["names"][2] = "z"
        leaf(physical, other, r, altered, "Stop.catalog")

        # Same strict layout stop, different physical messages. Even a
        # budget of one cannot justify continuing this out-of-profile scan.
        outside = tmp / (label + "-fragment")
        raw[ra+7] = 1
        outside.write_bytes(raw)
        assert sha(outside) == pins[outside.name]
        check(outside, hints, f"WholeImage.Stop.layout {r+2}")
        leaf(outside, stock, r, hints, "Stop.outside")
        extra = both + f"\nFragmentation of 0 bytes reported as 1 on page {r+2}"
        for mode in BASE["MODES"]:
            for cap, rows in enumerate(([one], [both], [extra], [extra, COUNT]), 1):
                assert reference(outside, mode, cap) == rows
                stats["outside reference only"] += 1

        # Another physical obligation can fail after the strict layout stop.
        extra_page = bytearray(physical.read_bytes()) + bytes(512)
        extra_page[28:32] = (5).to_bytes(4, "big")
        refused = tmp / (label + "-refused")
        refused.write_bytes(extra_page)
        leaf(refused, stock, r, hints, "WholeImage.Stop.ownership")

        raw[ra+7] = 0
        raw[ta+502] = 12
        refused.write_bytes(raw)
        leaf(refused, stock, r, hints, "Stop.projection")
        raw = bytearray(physical.read_bytes())
        raw[1544:1546], raw[1546:1548] = raw[1546:1548], raw[1544:1546]
        refused.write_bytes(raw)
        leaf(refused, stock, r, hints, "index shape, keys or order")

        check(stock, hints[::-1], "Stop.schedule")
        check(stock, hints + [primary(t)], "Stop.coverage")
        check(stock, [rowid(r), primary(t)], "Stop.coverage")
        bad = copy.deepcopy(hints)
        bad[order.index("t")]["names"][1:] = ["b", "v", "a"]
        check(stock, bad, "Stop.declaration")
        bad = copy.deepcopy(hints)
        bad[order.index("r")]["indexes"][0]["terms"][0][4] = 1
        check(stock, bad, "Stop.declaration")
        # An unsupported clustered record still stops after an earlier count.
        raw = bytearray(logical.read_bytes())
        raw[ta+502] = 12  # zero-length BLOB
        file = tmp / (label + "-unsupported")
        file.write_bytes(raw)
        check(file, hints, "Stop.projection")
        raw = bytearray(logical.read_bytes())
        assert raw[1536] == 10
        raw[1544:1546], raw[1546:1548] = raw[1546:1548], raw[1544:1546]
        file.write_bytes(raw)
        check(file, hints, "index shape, keys or order")

    # Separate descents, signed comparison across zero, and a rightmost
    # key equal to SQLite's initial LARGEST_INT64 bound.
    signed = [-(1 << 63), -1, 0, 1, (1 << 63) - 1]
    values = ",".join(f"({k},0)" for k in signed)
    f = create("signed", DDL["r"] + "INSERT INTO r(rowid,x) VALUES" + values)
    stock = f.read_bytes()
    assert stock[512] == 13 and stock[515:517] == b"\x00\x05"
    pointers = [stock[520+2*j:522+2*j] for j in range(5)]
    bad = tmp / "signed-inversions"
    for perm, cells in [([2, 0, 3, 1, 4], [2, 0]), ([1, 0, 2, 3, 4], [0])]:
        raw = bytearray(stock)
        raw[520:530] = b"".join(pointers[j] for j in perm)
        bad.write_bytes(raw)
        result = leaf(bad, f, 0, [rowid(0)])
        assert result["ids"] == [signed[j] for j in perm] and result["cells"] == cells
        assert result["integrity_check"]["all"][1] == len(cells)
    # Identical keys with distinct cell spans must still stop.
    off = 512 + int.from_bytes(pointers[3], "big")
    assert raw[off:off+2] == bytes.fromhex("0201")
    raw[off+1] = 0
    bad.write_bytes(raw)
    leaf(bad, f, 0, [rowid(0)], "Stop.outside")

    # The default limit truncates *inside* a single physical SQL row.
    f = create("many", DDL["r"] + "WITH RECURSIVE q(i) AS "
               "(SELECT 1 UNION ALL SELECT i+1 FROM q WHERE i<102) INSERT INTO r SELECT 0 FROM q",
               page_size=4096)
    raw = bytearray(f.read_bytes())
    assert raw[4096] == 13 and int.from_bytes(raw[4099:4101], "big") == 102
    raw[4104:4308] = b"".join(raw[i:i+2] for i in reversed(range(4104, 4308, 2)))
    bad = tmp / "many-inversions"
    bad.write_bytes(raw)
    result = leaf(bad, f, 0, [rowid(0)])
    for mode in BASE["MODES"]:
        default, used = result[mode]["default"]
        complete, total = result[mode]["all"]
        assert used == 100 and total == 101 and len(default) == len(complete) == 1

    f = create("rowid", DDL["r"] + DDL["ix"] + "INSERT INTO r VALUES(7)")
    check(f, [rowid(0, ix(f, 1))])
    f = create("primary", DDL["t"] + BASE["ROWS"])
    check(f, [primary(0)])
    # Interleaved explicit links and three owners. A new fourth owner
    # crosses the first hash resize and needs different order evidence.
    f = create("three", DDL["r"] + DDL["ix"] + DDL["t"] +
               'CREATE TABLE "u"("y" INT) STRICT; CREATE UNIQUE INDEX "iy" ON "r"("x");')
    hints = [rowid(3), primary(2), rowid(0, ix(f, 4, "iy"), ix(f, 1))]
    check(f, hints)
    bad = copy.deepcopy(hints)
    bad[2]["indexes"].reverse()
    check(f, bad, "Stop.schedule")
    bad[0]["indexes"].append(bad[2]["indexes"].pop())
    check(f, bad, "Stop.declaration")
    empty = f.read_bytes()
    sql(f, "WITH RECURSIVE q(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM q WHERE i<56)"
           " INSERT INTO r SELECT i FROM q; INSERT INTO t VALUES(0,5,0),(0,5,1)", write=True)
    raw = bytearray(f.read_bytes())
    assert len(empty) == len(raw)
    roots = {row["name"]: row["rootpage"] for row in sql(f, "SELECT name, rootpage FROM sqlite_schema")}
    for name in ("ix", "iy"):
        pos = (roots[name]-1)*512
        assert raw[pos] == empty[pos] == 10
        raw[pos:pos+512] = empty[pos:pos+512]
    pos = (roots["t"]-1)*512 + 502
    assert raw[pos] == 9
    raw[pos] = 0
    dirty = tmp / "three-dirty"
    dirty.write_bytes(raw)
    data = check(dirty, hints)
    counts = ["wrong # of entries in index iy", COUNT]
    assert data["integrity_check"]["3"] == [counts + [BASE["ERROR"]], [116, True]]
    assert data["quick_check"]["3"] == [counts + ["NULL value in t.b"], [3, False]]
    sql(f, 'CREATE TABLE "w"("z" INT) STRICT;', write=True)
    check(f, [rowid(5)] + hints, "Stop.schedule")
    # One branched rowid root. The compact index and the catalog are leaves.
    table = 'CREATE TABLE "r"("x" INTEGER NOT NULL, "z" TEXT) STRICT;'

    def stock_tree(name, n, indexed):
        f = create(name, table + (DDL["ix"] if indexed else "") +
                   f"WITH RECURSIVE q(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM q WHERE i<{n-1})"
                   " INSERT INTO r SELECT i,printf('%0100d',i) FROM q")
        prior = f.read_bytes()
        sql(f, f"INSERT INTO r VALUES({n},printf('%0100d',{n}))", write=True)
        assert sha(f) == pins[f.name]
        return f, prior

    def permute(raw, page, order):
        off = (page-1)*512
        assert raw[off] == 13 and raw[off+3:off+5] == b"\x00\x04"
        start = off + 8
        raw[start:start+8] = b"".join(raw[start+2*i:start+2*i+2] for i in order)

    def tree(f, hints, sites=(), height=2, stop=None, ordinal=None):
        before = sha(f)
        observed = json.loads(subprocess.check_output(
            [LEAN, "--tree", f, "0"], text=True, input=json.dumps(hints), timeout=30))
        assert sha(f) == before
        if stop:
            assert set(observed) == {"stop"} and stop in observed["stop"], (f.name, observed)
            stats["tree stops"] += 1
        else:
            assert observed["sites"] == sites and observed["height"] == height and observed["root"] == 2
        if sites:
            assert sha(f) == pins[f.name]
            # Project comparisons only. Stopped inputs have no Lean logical tail.
            trace = json.loads(subprocess.check_output(
                [LEAN, "--debit", f, "0"], text=True, input="[]", timeout=30))
            assert sha(f) == before
            steps = trace["comparisons"]
            assert len(steps) == (49 if height == 2 else 449)
            assert sum(s[4] for s in steps) == (40 if height == 2 else 360)
            assert [s[3] for s in steps] == [2**63-1] + [s[2] for s in steps[:-1]]
            charged = [j for j, (_, _, key, upper, leaf_rows) in enumerate(steps)
                       if key > upper or (key == upper and not leaf_rows)]
            assert [steps[j][:3] for j in charged] == sites
            if f.name == "branch-separator":
                assert [trace["views"][k][0] for k in ("1", "2", "3")] == [2, 5, 49]
                assert steps[1:5] == [[13, 2, 40, 39, 0], [13, 1, 38, 40, 0],
                                      [13, 0, 37, 38, 0], [2, 8, 37, 37, 0]]
                assert trace["views"]["1"][2] != trace["views"]["2"][2][:1]
            if f.name == "branch-hidden":
                assert steps[3:5] == [[13, 0, 38, 37, 0], [2, 8, 37, 38, 0]]
            physical = [f"Tree 2 page {p} cell {i}: Rowid {x} out of order" for p, i, x in sites]
            for mode in BASE["MODES"]:
                assert roots_for(f, mode) == ([2, 3, 1] if height == 2 else [2, 1])
                tail = [] if ordinal is None else [COUNT]
                if ordinal is not None and mode == "integrity_check":
                    tail.append(f"row {ordinal} missing from index ix")
                for cap in ("default", "all", *map(str, range(10))):
                    limit = 100 if cap in ("default", "0") else 2147483647 if cap == "all" else int(cap)
                    batch = "\n".join(["*** in database main ***", *physical[:limit]])
                    rows = [batch] + tail[:max(0, limit - len(physical))]
                    actual = reference(f, mode, cap)
                    assert actual == rows, (f.name, mode, cap)
                    visited, paid, grouped = trace["views"][cap]
                    end = charged[limit-1]+1 if limit <= len(charged) else len(steps)
                    assert visited == end and paid == min(limit, len(sites))
                    assert grouped == actual[:1] and actual[1:] == tail[:limit-paid]
                    stats["physical projections"] += 1
                    if verify_steps is not None:
                        verify_steps(f, mode, cap, limit, steps[:visited], paid, actual)
                    if stop:
                        stats["tree reference only"] += 1
                    else:
                        atoms = min(limit, len(physical) + len(tail))
                        assert observed[mode][cap] == [rows, atoms], (f.name, mode, cap)
                        stats["tree comparisons"] += 1
        return observed

    def fixture(name, raw):
        f = tmp / name
        f.write_bytes(raw)
        return f

    f, prior = stock_tree("branch-clean", 40, True)
    hints = [rowid(0, ix(f, 1))]
    assert check(f, hints)["integrity_check"]["all"][0] == ["ok"]
    tree(f, hints, stop="strictReadSucceeded")
    raw = bytearray(f.read_bytes())
    assert len(raw) == 13*512 and raw[512] == 5
    permute(raw, 13, [0, 1, 3, 2])
    single = [[13, 2, 40]]
    out = tree(fixture("branch-leaf", raw), hints, single)
    assert out["visits"][:3] == [[13, [37, 38, 40, 39]], [2, 8, 36], [12, [33, 34, 35, 36]]]

    # Restore the previous 39-entry index. Forward ordinal 39 is now rowid 40.
    raw[1024:1536] = prior[1024:1536]
    file = fixture("branch-count", raw)
    tree(file, hints, single, ordinal=39)
    tree(file, [rowid(0)], stop="Stop.coverage")
    extra = bytearray(raw)
    permute(extra, 4, [2, 1, 0, 3])
    tree(fixture("branch-both", extra), hints, single + [[4, 1, 2], [4, 0, 3]], ordinal=39)

    # The separator must be below every right-hand key and at least
    # every left-hand key, even when the first or last key hides a violation.
    pos = 512 + int.from_bytes(raw[540:542], "big") + 4
    assert raw[pos] == 36
    for name, key, sites in (("separator", 37, single + [[2, 8, 37]]),
                             ("upper", 35, single + [[12, 3, 36]])):
        extra = bytearray(raw)
        extra[pos] = key
        tree(fixture("branch-" + name, extra), hints, sites, stop="Stop.interval", ordinal=39)
    extra = bytearray(raw)
    permute(extra, 13, [1, 0, 3, 2])  # [38, 37, 39, 40]
    tree(fixture("branch-first", extra), hints, [[13, 0, 38]], ordinal=40)
    extra[pos] = 37
    tree(fixture("branch-hidden", extra), hints, [[13, 0, 38]], stop="Stop.interval", ordinal=40)

    extra = bytearray(raw)
    extra[512+7] = 1
    tree(fixture("branch-fragment", extra), hints, stop="Stop.outside")
    extra = bytearray(raw)
    extra[520:524] = (12).to_bytes(4, "big")  # repeated child
    tree(fixture("branch-link", extra), hints, stop="duplicatePage")
    extra = bytearray(raw)
    key = 12*512 + int.from_bytes(extra[12*512+8:12*512+10], "big") + 1
    assert extra[key] == 37
    extra[key] = 38
    tree(fixture("branch-duplicate", extra), hints, stop="Stop.traversal")
    extra = bytearray(raw)
    extra[1032:1034], extra[1034:1036] = extra[1034:1036], extra[1032:1034]
    tree(fixture("branch-index", extra), hints, stop="index shape, keys or order")

    f, _ = stock_tree("deep-clean", 360, False)
    hints = [rowid(0)]
    assert check(f, hints)["integrity_check"]["all"][0] == ["ok"]
    raw = bytearray(f.read_bytes())
    assert [j+1 for j in range(1, len(raw)//512) if raw[j*512] == 5] == [2, 71, 72]
    permute(raw, 94, [0, 1, 3, 2])
    permute(raw, 3, [1, 0, 2, 3])
    out = tree(fixture("deep-both", raw), hints, [[94, 2, 360], [3, 0, 2]], height=3)
    assert len(out["visits"]) == 179
    assert {v[0] for v in out["visits"][1::2]} == {2, 71, 72}

    print("Owner report controls passed", stats)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
