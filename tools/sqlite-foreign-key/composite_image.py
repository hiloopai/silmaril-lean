"""Read-only comparison with pinned SQLite on in-memory serializations."""
import json
from pathlib import Path
import subprocess
import sys

from check import database, value


PARENT = "CREATE TABLE p(a INTEGER, b INTEGER, UNIQUE(a,b)) STRICT"
CHILD = "CREATE TABLE c(x INTEGER, y INTEGER, FOREIGN KEY(x,y) REFERENCES p({})) STRICT"
INDEX = "sqlite_autoindex_p_1"
SIZE = 512


def fixture(default, order, parents, children, bad, child_first=False, interior=False):
    child = CHILD.format(order)
    with database(default) as db:
        db.execute(f"PRAGMA page_size={SIZE}")
        for stmt in ([child, PARENT] if child_first else [PARENT, child]):
            db.execute(stmt)
        db.executemany("INSERT INTO p(rowid,a,b) VALUES(?,?,?)", parents)
        db.execute("PRAGMA foreign_keys=OFF")
        db.executemany("INSERT INTO c(rowid,x,y) VALUES(?,?,?)", children)
        raw = db.serialize()

    with database(default) as db:
        db.deserialize(raw)
        assert value(db, "PRAGMA foreign_keys") == 1
        assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
        catalog = db.execute("SELECT name,sql,rootpage FROM sqlite_schema ORDER BY name COLLATE BINARY").fetchall()
        assert [r[:2] for r in catalog] == [("c", child), ("p", PARENT), (INDEX, None)]
        assert db.execute("PRAGMA index_list(p)").fetchall() == [(0, INDEX, 1, "u", 0)]
        assert db.execute(f"PRAGMA index_xinfo({INDEX})").fetchall() == [
            (0, 0, "a", 0, "BINARY", 1), (1, 1, "b", 0, "BINARY", 1), (2, -1, None, 0, "BINARY", 0)]
        pairs = list(zip("xy", order.split(","), strict=True))
        assert db.execute("PRAGMA foreign_key_list(c)").fetchall() == [
            (0, i, "p", src, dst, "NO ACTION", "NO ACTION", "NONE") for i, (src, dst) in enumerate(pairs)]
        diagnostics = sorted(db.execute("PRAGMA foreign_key_check"))
        assert diagnostics == [("c", i, "p", 0) for i in bad]
        return raw, {
            "sources": [list(r[:2]) for r in catalog], "roots": [r[2] for r in catalog],
            "pairs": list(map(list, pairs)), "count": len(bad), "bad": list(map(list, diagnostics)),
            "p": list(map(list, db.execute("SELECT rowid,a,b FROM p NOT INDEXED ORDER BY rowid"))),
            "c": list(map(list, db.execute("SELECT rowid,x,y FROM c ORDER BY rowid"))),
            "index": list(map(list, db.execute(f"SELECT a,b,rowid FROM p INDEXED BY {INDEX} ORDER BY a,b,rowid"))),
            "interior": interior,
        }


def cases(default):
    lo, hi = -(2**63), 2**63 - 1
    parents = [(-2, 11, 22), (3, 33, 44), (4, None, 22), (5, None, 22),
               (6, 33, None), (7, 33, None), (8, lo, hi)]
    partial = [(5, None, 999), (6, 999, None), (7, None, None)]
    children = [(-8, lo, hi), (1, 11, 22), (2, 22, 11), (3, 11, 44), (4, 44, 11),
                *partial, (8, 99, 22), (9, 99, 22)]
    for order, bad in [("a,b", [2, 3, 4, 8, 9]), ("b,a", [-8, 1, 3, 4, 8, 9])]:
        yield fixture(default, order, parents, children, bad)
        yield fixture(default, order, [], partial, [], child_first=True)
        yield fixture(default, order, [], [*partial, (8, 11, 22)], [8])
    # The index is large enough to contain interior records. Every key is referenced.
    big = [(i, i * 101, -i * 103) for i in range(60)]
    yield fixture(default, "b,a", big, [(i, y, x) for i, x, y in big], [], interior=True)

    # Missing table is a catalog refusal. SQLite's row diagnostic still exempts NULL.
    child = CHILD.format("a,b")
    with database(default) as db:
        db.execute(child)
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("INSERT INTO c VALUES(NULL,9),(11,22)")
        assert db.execute("PRAGMA foreign_key_check").fetchall() == [("c", 2, "p", 0)]
        yield db.serialize(), "catalog refusal"
    for statements in [[PARENT.replace("UNIQUE(a,b)", "UNIQUE(b,a)"), child],
                       [PARENT, child, "CREATE TABLE q(k)"],
                       [PARENT, child.replace("p(a,b)", "p(a,b) ON DELETE CASCADE")]]:
        with database(default) as db:
            for sql in statements:
                db.execute(sql)
            assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            assert db.execute("PRAGMA foreign_key_check").fetchall() == []
            yield db.serialize(), "catalog refusal"

    # Sorted, equal-sized leaf from another disposable in-memory image.
    # Changing only the suffix must fail even if FK prefix lookup still succeeds.
    base, spec = fixture(default, "a,b", [(5, 11, 22)], [(1, 11, 22)], [])
    start = (spec["roots"][2] - 1) * SIZE
    for other in [(5, 22, 11), (6, 11, 22)]:
        donor, info = fixture(default, "a,b", [other], [], [])
        assert spec["roots"] == info["roots"]
        mixed = base[:start] + donor[start:start + SIZE] + base[start + SIZE:]
        with database(default) as db:
            db.deserialize(mixed)
            assert db.execute("PRAGMA integrity_check").fetchall() != [("ok",)]
            assert bool(db.execute("PRAGMA foreign_key_check").fetchall()) == (other[1:] != (11, 22))
        yield mixed, "index mismatch"


def run(default):
    images = list(cases(default))
    driver = Path(__file__).with_name("CompositeImageVectors.lean")
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run", driver],
        input="".join(json.dumps(list(raw)) + "\n" for raw, _ in images), text=True)
    for i, ((_, expected), line) in enumerate(zip(images, output.splitlines(), strict=True)):
        actual = json.loads(line)
        if isinstance(actual, dict):
            actual["bad"].sort()
        assert actual == expected, (i, actual, expected)
    assert len(images) == 13
    return images


if __name__ == "__main__":
    run(int(sys.argv[1]))
    print(f"default={sys.argv[1]}: 7 composite snapshots agree, 4 catalog refusals, 2 index mismatches")
