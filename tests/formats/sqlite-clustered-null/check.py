"""Observe NULL terms only on disposable copies of checked clustered trees."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "sqlite-clustered-report/check.py"))
ORACLE, digest = BASE["ORACLE"], BASE["digest"]
LEAN = BASE["ROOT"] / ".lake/build/bin/sqlite-clustered-null-regression"
DDL, ORDER = BASE["DDL"], BASE["ERROR"]
MIN, MAX = -(2**63), 2**63 - 1
START = 100000000000000000


def phases(terms):
    prev = None
    for k, (b, a, _) in enumerate(terms, 1):
        pair = tuple(MIN - 1 if x is None else x for x in (b, a))
        if prev is not None and pair <= prev:
            yield [k, ORDER]
        prev = pair if b is not None else None
        for name, term in (("a", a), ("b", b)):
            if term is None:
                yield [k, "NULL value in t." + name]


def compare(tmp):
    for line in (ORACLE / "SHA256SUMS").read_text().splitlines():
        pin, name = line.split()
        assert digest(ORACLE / name) == pin
    (tmp / "libsqlite3.so.0").symlink_to(ORACLE / "libsqlite3.so")

    def sql(file, stmt, write=False):
        cmd = [ORACLE / "sqlite3", "-init", "/dev/null", "-batch", "-bail", "-json"]
        if not write:
            cmd.append("-readonly")
        return subprocess.check_output([*cmd, file, stmt], text=True, cwd=tmp,
                                       env={**os.environ, "LD_PRELOAD": "", "LD_LIBRARY_PATH": str(tmp)})

    assert BASE["SOURCE"] in sql(":memory:", "SELECT sqlite_source_id()", write=True)
    stats = {"typed": 0, "null": 0, "ordered comparisons": 0, "stops": 0}

    def create(name, data="", ddl=DDL):
        f = tmp / name
        sql(f, "PRAGMA page_size=512; PRAGMA auto_vacuum=none;" + ddl + ";" + data, write=True)
        return f

    def check(file, stop=None):
        pin = digest(file)
        observed = json.loads(subprocess.check_output([LEAN, file], text=True))
        if stop:
            assert set(observed) == {stop}, (file.name, observed.keys())
            stats["stops"] += 1
        else:
            terms = [[r["b"], r["a"], r["v"]] for r in json.loads(sql(file, "SELECT b,a,v FROM t") or "[]")]
            assert terms == observed["terms"], file.name
            schedule = list(phases(terms))
            assert observed["schedule"] == schedule, file.name
            null = any(b is None or a is None for b, a, _ in terms)
            stats["null" if null else "typed"] += 1
            for mode in BASE["MODES"]:
                messages = [s for _, s in schedule if mode == "integrity_check" or s != ORDER]
                total = len(messages)
                caps = list(range(9)) + ([99, 100, 101, total-1, total, total+1] if total > 100 else [])
                assert set(observed[mode]) == {"all", "default", *map(str, caps)}
                for key, (rows, meta) in observed[mode].items():
                    arg = "" if key == "default" else f"({2147483647 if key == 'all' else key})"
                    stock = [r[mode] for r in json.loads(sql(file, f"PRAGMA main.{mode}{arg}"))]
                    limit = total if key == "all" else 100 if key in ("0", "default") else int(key)
                    assert rows == stock == (messages[:limit] or ["ok"]), (file.name, mode, key, rows, stock)
                    assert meta == [total, total > limit], (file.name, mode, key, meta)
                    stats["ordered comparisons"] += 1
        assert digest(file) == pin
        return observed

    def edit(name, source, patches, stop=None):
        raw = bytearray(source.read_bytes())
        for offset, content in patches:
            raw[offset:offset+len(content)] = content
        file = tmp / name
        file.write_bytes(raw)
        return check(file, stop)

    check(create("empty"))
    # Reproduce the three projection stops of the strict suite byte for byte.
    one = create("one.db", "INSERT INTO t VALUES(0,5,1)")
    pair = create("pair.db", "INSERT INTO t VALUES(0,5,0),(0,5,1)")
    edit("null-a.db", one, [(1021, b"\0")])
    edit("null-b.db", one, [(1020, b"\0")])
    edit("null-second.db", pair, [(1014, b"\0")])
    strict_pins = (HERE.parent / "sqlite-clustered-report/fixtures.sha256").read_text().splitlines()
    expected = {name: pin for pin, name in map(str.split, strict_pins)}
    for file in tmp.glob("*.db"):
        assert digest(file) == expected[file.name], file.name

    small = create("small", f"INSERT INTO t VALUES(0,{MAX},0),(1,{MAX},0),(0,{MAX},1)")
    data = check(small)
    slots = [512 + offset + 2 for page, (offset, interior) in data["sites"] if page == 2 and not interior]
    assert slots == [1013, 1000, 987]
    # Every NULL placement in the six key terms, including ties on the
    # first column and a change of leading term before the last record.
    for mask in range(1, 64):
        edit(f"mask-{mask}", small, [(slots[i//2] + i%2, b"\0") for i in range(6) if mask >> i & 1])

    def signed_case(name, terms):
        patches = []
        for slot, (b, a) in zip(slots, terms, strict=True):
            code = {None: 0, 0: 8, 1: 9, MIN: 6, MAX: 6}
            # Move the eight payload bytes into at most one key term.
            v = None if 6 in (code[b], code[a]) else MAX
            fields = (b, a, v)
            number, = [x for x in fields if code[x] == 6]
            patches.append((slot, bytes(code[x] for x in fields) + number.to_bytes(8, "big", signed=True)))
        edit(name, small, patches)

    signed_case("first-b", [(None, MAX), (MIN, 0), (MAX, 0)])
    signed_case("last-b", [(MAX, 1), (MIN, 1), (None, 1)])
    signed_case("middle-a", [(0, MIN), (0, None), (0, MAX)])
    signed_case("first-a", [(0, None), (0, MIN), (0, MAX)])
    signed_case("repeat-b", [(None, MAX), (None, MIN), (None, MIN)])
    signed_case("duplicate", [(0, MAX), (0, MAX), (0, MIN)])

    source = create("source", "WITH RECURSIVE r(i) AS (SELECT 0 UNION ALL SELECT i+1 FROM r WHERE i<959)"
                    f" INSERT INTO t SELECT {START}+i,NULL,0 FROM r")
    mapped = tmp / "mapped"
    mapped.write_bytes(source.read_bytes())
    sql(mapped, "PRAGMA auto_vacuum=incremental; VACUUM;", write=True)

    for file, root in [(source, 2), (mapped, 3)]:
        data = check(file)
        assert data["height"] == 3 and data["root"] == root and len(data["terms"]) == 960
        # Locate cells using the existing assembly evidence. The stock
        # eight-byte value identifies the traversal ordinal independently.
        raw = file.read_bytes()
        sites = {}
        for page, (offset, interior) in data["sites"]:
            p = 512*(page-1) + offset + (4 if interior else 0)
            assert raw[p:p+5] == bytes.fromhex("0c04080600")
            k = int.from_bytes(raw[p+5:p+13], "big") - START + 1
            sites[k] = (p+2, page, interior)
        assert sorted(sites) == list(range(1, 961))
        pivot = min(k for k, (_, page, _) in sites.items() if page == root)
        assert sites[pivot][2] and not sites[pivot-1][2] and not sites[pivot+1][2]
        assert not sites[1][2] and not sites[960][2]

        def alter(label, changes):
            codes = {"b": [0, 6, 0], "a": [8, 0, 6], "both": [0, 0, 6]}
            result = edit(file.name + "-" + label, file,
                          [(sites[k][0], bytes(codes[v])) for k, v in changes.items()])
            assert {k for k, (b, a, _) in enumerate(result["terms"], 1)
                    if b is None or a is None} == set(changes)
            return result

        for term in ("a", "b", "both"):
            alter("interior-" + term, {pivot: term})
        alter("boundary", {1: "a", pivot-1: "b", pivot: "both", pivot+1: "a", 960: "b"})
        many = alter("many", {i: "a" for i in range(1, 121)})
        assert many["schedule"][99:101] == [[51, ORDER], [51, "NULL value in t.a"]]

    # Unsupported records anywhere stop even if an earlier NULL would
    # fill a small budget. Include a two-field record and a long header.
    for name, patch in [("blob-key", b"\x0c"), ("reserved", b"\x0a"),
                        ("real-tail", b"\x09\x08\x07"), ("text-tail", b"\x09\x08\x1d" + b"12345678")]:
        edit(name, small, [(slots[0], b"\0"), (slots[-1], patch)], "projection")
    edit("width", small, [(slots[0]-1, bytes.fromhex("03010600"))], "projection")
    edit("long-header", small, [(slots[0]-1, bytes.fromhex("0580080105"))], "projection")
    check(create("ddl", ddl=DDL.replace('KEY("b", "a")', 'KEY("a", "b")')), "declaration")
    check(create("index", ddl=DDL + '; CREATE INDEX tv ON t(v)'), "declaration")
    edit("fragment", source, [(519, b"\x01")], "physical")
    edit("map", mapped, [(512, b"\x02")], "physical")

    # Pin stock seeds. Every edit above is deterministic at checked sites.
    pins = (HERE / "seeds.sha256").read_text().splitlines()
    assert {f.name: digest(f) for f in (small, source, mapped)} == {n: p for p, n in map(str.split, pins)}
    print("Clustered NULL diagnostics passed", stats)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
