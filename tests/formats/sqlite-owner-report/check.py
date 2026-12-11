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


def compare(tmp):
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
    stats = {"completed": 0, "comparisons": 0, "stops": 0, "physical reference only": 0}
    pins = {n: h for h, n in map(str.split, (HERE / "fixtures.sha256").read_text().splitlines())}

    def create(name, ddl):
        file = tmp / name
        sql(file, "PRAGMA page_size=512; PRAGMA auto_vacuum=none;" + ddl, write=True)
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

    def check(f, hints, stop=None):
        pin = sha(f)
        observed = json.loads(subprocess.check_output([LEAN, f], text=True, input=json.dumps(hints)))
        if stop:
            assert set(observed) == {"stop"} and stop in observed["stop"], (f.name, observed)
            stats["stops"] += 1
        else:
            assert "stop" not in observed, (f.name, observed)
            for mode in BASE["MODES"]:
                ops = sql(f, ".explain off", "EXPLAIN PRAGMA main." + mode)
                vector, = [json.loads(op["p4"]) for op in ops if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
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
        for mode in BASE["MODES"]:
            for cap, rows in [(1, [one]), (2, [both]), (3, [both, COUNT])]:
                assert reference(physical, mode, cap) == rows
                stats["physical reference only"] += 1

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
    print("Owner report controls passed", stats)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
