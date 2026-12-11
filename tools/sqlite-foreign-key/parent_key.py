"""SQLite 3.54.1 controls for resolved FK parent keys. All databases stay in memory."""

import json
import sqlite3
import sys
from contextlib import closing

SOURCE = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
CHECK = "PRAGMA foreign_key_check(c)"
DEFAULT = int(sys.argv[1])
assert sqlite3.sqlite_version == "3.54.1"
cases = []


def expect_mismatch(db, label):
    for query in (CHECK, "EXPLAIN " + CHECK):
        try:
            db.execute(query).fetchall()
        except sqlite3.OperationalError as err:
            assert err.sqlite_errorname == "SQLITE_ERROR", (label, err)
            assert str(err) == 'foreign key mismatch - "c" referencing "p"', (label, err)
        else:
            raise AssertionError((label, "expected mismatch"))


def lookup(db, label, expected, alias):
    # Each probe has one FK and uses ordinary child columns on cursor 0.
    # Follow the registers of the parent lookup back to the child column IDs.
    program = db.execute("EXPLAIN " + CHECK).fetchall()
    lookups = [r for r in program if r[1] in ("Found", "SeekRowid")]
    assert len(lookups) == 1, label
    _, op, cursor, _, start, size, *_ = lookups[0]
    assert op == ("SeekRowid" if alias else "Found"), label
    assert alias or int(size) == len(expected), label
    roots = [r[3] for r in program if r[1] == "OpenRead" and r[2] == cursor]
    assert len(roots) == 1, label
    loads = {r[4]: r[3] for r in program if r[1] == "Column" and r[2] == 0}
    physical = tuple(loads[start + i] for i in range(len(expected)))
    assert physical == expected, (label, physical, expected)
    ops = ("Column", "OpenRead", "Affinity", "IsNull", "Found", "SeekRowid")
    return dict(columnLoads=physical, lookupRoot=roots[0],
                program=[r[:6] for r in program if r[1] in ops])


def probe(label, definition, target, expected, bad=(), *, src="x,y", indexes=(),
          parent=(11, 22), children=((11, 22), (22, 11)), suffix="", alias=False, selected=None):
    with closing(sqlite3.connect(":memory:", isolation_level=None, cached_statements=0)) as db:
        def rows(sql):
            return db.execute(sql).fetchall()

        assert rows("SELECT sqlite_source_id()") == [(SOURCE,)]
        assert rows("SELECT sqlite_compileoption_used('OMIT_FOREIGN_KEY') "
                    "OR sqlite_compileoption_used('OMIT_TRIGGER')") == [(0,)]
        assert rows("PRAGMA foreign_keys") == [(DEFAULT,)]
        db.execute("PRAGMA foreign_keys=OFF")
        assert rows("PRAGMA foreign_keys") == [(0,)]
        db.execute(f"CREATE TABLE p({definition}){suffix}")
        for ddl in indexes:
            db.execute(ddl)
        db.execute("INSERT INTO p VALUES(" + ",".join("?" for _ in parent) + ")", parent)
        target_sql = f"({target})" if target is not None else ""
        db.execute(f"CREATE TABLE c(x,y,z,FOREIGN KEY({src}) REFERENCES p{target_sql})")
        for child in children:
            db.execute("INSERT INTO c VALUES(?,?,?)", child + (None,) * (3 - len(child)))
        db.execute("PRAGMA foreign_keys=ON")
        assert rows("PRAGMA foreign_keys") == [(1,)]

        listed = rows("PRAGMA foreign_key_list(c)")
        assert [r[3] for r in listed] == src.split(","), label
        assert [r[4] for r in listed] == (target.split(",") if target else [None] * len(listed)), label
        catalog = rows("SELECT name,rootpage,sql FROM sqlite_schema ORDER BY name")
        entry = dict(label=label, catalog=catalog, parent=parent, children=children, declared=listed,
                     indexes={name: rows(f"PRAGMA index_xinfo({name})")
                              for _, name, *_ in rows("PRAGMA index_list(p)")})
        cases.append(entry)
        if expected is None:
            expect_mismatch(db, label)
            entry.update(result="foreign key mismatch")
            return
        diagnoses = sorted(rows(CHECK))
        assert diagnoses == [("c", i, "p", 0) for i in bad], (label, diagnoses, bad)
        entry.update(result="resolved", bad=diagnoses, **lookup(db, label, expected, alias))
        if selected is not None:
            assert [entry["lookupRoot"]] == [r for n, r, _ in catalog if n == selected], label


ab = "a INTEGER,b INTEGER"
u = ab + ",UNIQUE(a,b)"
pk = ab + ",PRIMARY KEY(b,a)"
probe("ordered UNIQUE", u, "a,b", (0, 1), [2])
probe("reversed UNIQUE", u, "b,a", (1, 0), [1])
probe("case-folded target", u, "B,A", (1, 0), [1])
probe("three-cycle", ab + ",d INTEGER,UNIQUE(a,b,d)", "b,d,a", (2, 0, 1), [2], src="x,y,z",
      parent=(11, 22, 33), children=((22, 33, 11), (33, 11, 22)))
probe("child column ids differ from FK slots", u, "b,a", (0, 2), [2], src="z,x",
      children=((11, 0, 22), (22, 0, 11)))
probe("descending UNIQUE", ab, "b,a", (1, 0), [1], indexes=["CREATE UNIQUE INDEX k ON p(a DESC,b)"])

probe("implicit indexed PK", pk + ",UNIQUE(a,b)", None, (0, 1), [1])
probe("competing distinct keys", pk, "b,a", (1, 0), [1],
      indexes=["CREATE UNIQUE INDEX k ON p(a,b)"], selected="k")
probe("implicit ignores competing key", pk, None, (0, 1), [1],
      indexes=["CREATE UNIQUE INDEX k ON p(a,b)"], selected="sqlite_autoindex_p_1")
probe("explicit indexed PK", pk, "a,b", (1, 0), [2])
probe("implicit clustered PK", pk, None, (0, 1), [1], suffix=" WITHOUT ROWID")
probe("explicit clustered PK", pk, "a,b", (1, 0), [2], suffix=" WITHOUT ROWID")

probe("implicit without PK", u, None, None)
probe("implicit wrong arity with other UNIQUE", pk + ",UNIQUE(a)", None, None, src="x")
probe("incomplete UNIQUE prefix", u, "a", None, src="x")
probe("missing named term", u, "a,d", None)
probe("repeated requested term", u, "a,A", None)
probe("two separate UNIQUEs", ab + ",UNIQUE(a),UNIQUE(b)", "b,a", None)
for label, ddl in [
        ("nonunique", "CREATE INDEX k ON p(a,b)"),
        ("partial", "CREATE UNIQUE INDEX k ON p(a,b) WHERE a IS NOT NULL"),
        ("expression", "CREATE UNIQUE INDEX k ON p(a,abs(b))"),
        ("mismatched collation", "CREATE UNIQUE INDEX k ON p(a COLLATE NOCASE,b)")]:
    probe(label, ab, "b,a", None, indexes=[ddl])
probe("partial skipped for matching UNIQUE", u, "b,a", (1, 0), [1],
      indexes=["CREATE UNIQUE INDEX k ON p(a,b) WHERE a IS NOT NULL"])

coll = "a TEXT,b TEXT,PRIMARY KEY(a COLLATE NOCASE,b DESC)"
text = dict(parent=("ABC", "D"), children=(("abc", "D"), ("ABC", "D")))
probe("implicit PK override", coll, None, (0, 1), **text)
probe("explicit PK override", coll, "a,b", None, **text)
probe("explicit compatible alternative", coll, "a,b", (0, 1), [1],
      indexes=["CREATE UNIQUE INDEX k ON p(a,b)"], **text)
probe("explicit declared collation", "a TEXT COLLATE NOCASE,b TEXT,UNIQUE(a,b)", "a,b", (0, 1), **text)
for target in [None, "ID", "rowid", "_rowid_", "oid"]:
    probe("alias " + str(target), "id INTEGER PRIMARY KEY,b INTEGER", target,
          (0,) if target in (None, "ID") else None, [2], src="x", alias=True)

# Repeated parent terms are outside the permutation proof. They can shadow
# a valid key and even make SQLite ignore a missing requested name.
shadow_rows = ((11, 999), (12, 22))
probe("repeated index term", ab + ",UNIQUE(a,a)", "a,b", (0, 0), [2], children=shadow_rows)
probe("repeated request and index", ab + ",UNIQUE(a,a)", "a,a", (0, 0), [2], children=shadow_rows)
probe("repeated index shadows eligible key", u, "a,b", (0, 0), [2],
      indexes=["CREATE UNIQUE INDEX k ON p(a,a)"], selected="k", children=shadow_rows)
probe("repeated index ignores absent named column", ab + ",UNIQUE(a,a)", "a,d", (0, 0), [2],
      children=shadow_rows)
probe("implicit repeated PK", ab + ",PRIMARY KEY(a,a)", None, (0, 1), [2], children=((11, 11), (11, 999)))

# Repeated child IDs can still come from distinct declaration slots.
probe("repeated child column", u, "a,b", (0, 0), [2], src="x,x", parent=(11, 11))

print(json.dumps(dict(sourceId=SOURCE, cases=cases), indent=2))
