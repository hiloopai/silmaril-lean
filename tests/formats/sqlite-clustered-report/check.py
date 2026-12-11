"""Compare clustered reports against the pinned shell on disposable images."""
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
LEAN = ROOT / ".lake/build/bin/sqlite-clustered-report-regression"
SOURCE = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
DDL = 'CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID'
ROWS = """WITH RECURSIVE r(i) AS (SELECT 0 UNION ALL SELECT i+1 FROM r WHERE i<479)
INSERT INTO t SELECT 100000000000000000+i%8, CASE WHEN i%19<>0 THEN 110000000000000000+i END,
                     100000000000000000+i/8 FROM r;"""
MODES = ("quick_check", "integrity_check")
ERROR = "row not in PRIMARY KEY order for t"


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        pin, name = line.split()
        assert digest(ORACLE / name) == pin
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(file, *args, write=False):
        cmd = [ORACLE / "sqlite3", "-init", "/dev/null", "-batch", "-bail", "-json"]
        if not write:
            cmd.append("-readonly")
        return subprocess.check_output([*cmd, file, *args], text=True, cwd=tmp,
                                       env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)})

    def create(label, ddl=DDL, data=""):
        file = tmp / (label + ".db")
        sql(file, "PRAGMA page_size=512; PRAGMA auto_vacuum=none;" + ddl + ";" + data, write=True)
        return file

    def edit(file, label, offset, original, replacement):
        data = bytearray(file.read_bytes())
        assert data[offset] == original
        data[offset] = replacement
        target = tmp / (label + ".db")
        target.write_bytes(data)
        return target

    def oracle(file, mode, cap):
        arg = "" if cap == "default" else f"({2147483647 if cap == 'all' else cap})"
        return [r[mode] for r in json.loads(sql(file, f"PRAGMA main.{mode}{arg}"))]

    assert SOURCE in sql(":memory:", "SELECT sqlite_source_id()", write=True)
    stats = {"admitted": 0, "comparisons": 0, "stops": 0, "reference only": 0}

    def check(file, ordinals=(), stop=None, reference="ok", full=None):
        before = digest(file)
        data = json.loads(subprocess.check_output([LEAN, file], text=True))
        if stop is not None:
            assert set(data) == {"stop"} and stop in data["stop"], (file.name, data)
            for mode in MODES:
                expected = full if full is not None and mode == "integrity_check" else [reference]
                for cap in ("default", "0", "1", "2", "all"):
                    rows = expected[:int(cap)] if cap in ("1", "2") else expected
                    assert oracle(file, mode, cap) == rows, (file.name, mode, cap)
                    stats["reference only"] += 1
            stats["stops"] += 1
        else:
            assert "stop" not in data and data["ordinals"] == list(ordinals), (file.name, data.get("stop"))
            records = json.loads(sql(file, "SELECT a,v,b FROM t") or "[]")
            assert data["rows"] == [[r["a"], r["v"], r["b"]] for r in records]
            keys = [(b, a) for a, _, b in data["rows"]]
            assert list(ordinals) == [i + 2 for i, (x, y) in enumerate(zip(keys, keys[1:])) if x >= y]
            for mode in MODES:
                ops = json.loads(sql(file, ".explain off", "EXPLAIN PRAGMA main." + mode))
                vector, = [json.loads(op["p4"]) for op in ops if op["opcode"] == "IntegrityCk" and op["p5"] == 0]
                assert vector == [data["root"], 1], (file.name, mode, vector)
                n = len(ordinals) if mode == "integrity_check" else 0
                caps = [0, 1, 2, 3] + ([99, 100, 101, n-1, n, n+1] if n > 100 else [])
                assert set(data[mode]) == {"all", "default", *map(str, caps)}
                for key, view in data[mode].items():
                    limit = n if key == "all" else 100 if key in ("0", "default") else int(key)
                    rows = oracle(file, mode, key)
                    assert rows == ([ERROR] * min(n, limit) or ["ok"]), (file.name, mode, key)
                    assert view == {"rows": rows, "total": n, "truncated": n > limit}, (file.name, mode, key)
                    stats["comparisons"] += 1
            stats["admitted"] += 1
        assert digest(file) == before
        return data

    check(create("empty"))
    check(create("bounds", data="INSERT INTO t VALUES(-9223372036854775808,NULL,-1),"
                                "(9223372036854775807,-77,-1);"))
    stock = create("source", data=ROWS)
    mapped = tmp / "mapped.db"
    shutil.copyfile(stock, mapped)
    sql(mapped, "PRAGMA auto_vacuum=incremental; VACUUM;", write=True)
    sql(mapped, "VACUUM INTO 'detached.db';", write=True)
    baseline = check(stock)
    for file, root, interiors in [(stock, 2, 30), (mapped, 3, 28), (tmp/"detached.db", 3, 28)]:
        data = baseline if file == stock else check(file)
        assert data["root"] == root and data["mapped"] == (root == 3)
        assert data["height"] == 3 and data["interiors"] == interiors
        assert len(data["rows"]) == 480 and data["rows"] == baseline["rows"]

    # Fixed second interior cell of root 2 in the pinned source.
    # The two key integers and the nullable payload each occupy eight bytes here.
    raw = stock.read_bytes()
    assert raw[512] == 2 and raw[526:528] == (454).to_bytes(2, "big")
    cell = 512 + 454
    assert raw[cell+4:cell+9] == bytes.fromhex("1c04060606")
    payload = check(edit(stock, "payload", cell+32, 109, 110))
    assert payload["rows"][365][1] == baseline["rows"][365][1] + 1
    check(edit(stock, "duplicate", cell+24, 5, 4), [366])
    check(edit(stock, "separated", cell+24, 5, 3), [366])
    check(edit(stock, "order", cell+16, 45, 90), [367])
    descending = create("descending", DDL.replace('KEY("b", "a")', 'KEY("b" DESC, "a" DESC)'), ROWS)
    sql(descending, ".dbconfig defensive off", "PRAGMA writable_schema=ON;"
        "UPDATE sqlite_schema SET sql=replace(sql,' DESC','');", write=True)
    check(descending, range(2, 481))

    # NULL and integer constants 0/1 use no payload bytes. Either NULL
    # primary term fails the shared projection before logical reporting.
    one = create("one", data="INSERT INTO t VALUES(0,5,1)")
    check(one)
    assert one.read_bytes()[-6:] == bytes.fromhex("050409080105")
    for col, offset, serial in [("a", -3, 8), ("b", -4, 9)]:
        check(edit(one, "null-" + col, offset, serial, 0),
              stop="Stop.projection", reference=f"NULL value in t.{col}")
    pair = create("pair", data="INSERT INTO t VALUES(0,5,0),(0,5,1)")
    check(pair)
    assert pair.read_bytes()[-12:] == bytes.fromhex("050409080105050408080105")
    check(edit(pair, "null-second", -10, 9, 0), stop="Stop.projection",
          reference="NULL value in t.b", full=[ERROR, "NULL value in t.b"])
    check(edit(stock, "fragment", 519, 0, 1), stop="Stop.layout 2",
          reference="*** in database main ***\nFragmentation of 0 bytes reported as 1 on page 2")
    check(edit(mapped, "map", 512, 1, 2), stop="Stop.pointerMap",
          reference="*** in database main ***\nBad ptr map entry key=3 expected=(1,0) got=(2,0)")
    check(create("other-key", DDL.replace('KEY("b", "a")', 'KEY("a", "b")')), stop="Refusal.declaration")
    check(create("secondary", DDL + '; CREATE INDEX "tv" ON "t"("v")'), stop="Refusal.catalog")

    hashes = {f.name: digest(f) for f in tmp.glob("*.db")}
    pins = Path(__file__).with_name("fixtures.sha256").read_text().splitlines()
    assert hashes == {name: pin for pin, name in map(str.split, pins)}, hashes
    print("Clustered integrity controls passed", stats)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
