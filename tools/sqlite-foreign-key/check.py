"""Compare Lean vectors with a freshly compiled, dynamically loaded amalgamation."""
from contextlib import closing
from itertools import product
import json
from pathlib import Path
import sqlite3
import sys

SOURCE = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def value(db, sql):
    return db.execute(sql).fetchone()[0]


def database(default):
    # No implicit BEGIN, statement cache, or executescript-induced COMMIT in a trace.
    db = sqlite3.connect(":memory:", isolation_level=None, cached_statements=0)
    assert sqlite3.sqlite_version == "3.54.1" and value(db, "SELECT sqlite_source_id()") == SOURCE
    assert not value(db, "SELECT sqlite_compileoption_used('OMIT_FOREIGN_KEY') "
                         "OR sqlite_compileoption_used('OMIT_TRIGGER')")
    assert value(db, "PRAGMA foreign_keys") == default
    db.execute("PRAGMA foreign_keys=ON")
    assert value(db, "PRAGMA foreign_keys") == 1
    return closing(db)


def accepted(db, sql, params=()):
    try:
        db.execute(sql, params)
        return True
    except sqlite3.IntegrityError as err:
        # RESTRICT uses an internal trigger; unrelated constraints must fail the test.
        assert err.sqlite_errorname in ("SQLITE_CONSTRAINT_FOREIGNKEY", "SQLITE_CONSTRAINT_TRIGGER")
        assert str(err) == "FOREIGN KEY constraint failed"
        return False


def succeeds(db, sql, message="foreign key mismatch"):
    try:
        db.execute(sql)
        return True
    except sqlite3.OperationalError as err:
        assert err.sqlite_errorname == "SQLITE_ERROR" and message in str(err)
        return False


def statements(default):
    """Three independent probes of a NO ACTION statement in an open transaction."""
    parents = {"i": [0, 1, 3], "d": [0, 2], "e": [0, 1, 2]}

    def seed(db):
        assert value(db, "PRAGMA defer_foreign_keys") == 0
        for name, keys in parents.items():
            db.execute(f"CREATE TABLE {name}(k INTEGER PRIMARY KEY) STRICT")
            db.executemany(f"INSERT INTO {name} VALUES(?)", [(k,) for k in keys])
        db.execute("CREATE TABLE c(k INTEGER REFERENCES i(k) "
                   "REFERENCES d(k) DEFERRABLE INITIALLY DEFERRED "
                   "REFERENCES e(k) DEFERRABLE INITIALLY DEFERRED) STRICT")
        db.execute("INSERT INTO c VALUES(0)")

    def counts(db):
        ids = {row[0]: row[2] for row in db.execute("PRAGMA foreign_key_list(c)")}
        assert sorted(ids.values()) == sorted(parents)
        bad = []
        for table, rowid, parent, fk_id in db.execute("PRAGMA foreign_key_check(c)"):
            assert (table, rowid, parent) == ("c", 1, ids[fk_id])
            bad.append(parent)
        return [bad.count(name) for name in parents]

    def gate(db, sql, params=()):
        try:
            db.execute(sql, params)
            return True
        except sqlite3.IntegrityError as err:
            assert err.sqlite_errorcode == sqlite3.SQLITE_CONSTRAINT_FOREIGNKEY
            return False

    update = "UPDATE c SET k=?"
    for key in (2, 3, 0):
        # Recount the candidate separately, even if the enabled gate will refuse it.
        with database(default) as probe:
            seed(probe)
            probe.execute("PRAGMA foreign_keys=OFF")
            assert value(probe, "PRAGMA foreign_keys") == 0
            probe.execute(update, (key,))
            candidate = counts(probe)

        with database(default) as db:
            seed(db)
            db.execute("BEGIN")
            db.execute(update, (1,))
            before = counts(db)
            ok = gate(db, update, (key,))
            assert db.in_transaction
            assert value(db, "SELECT k FROM c") == (key if ok else 1)
            assert counts(db) == (candidate if ok else before)
            # A refused statement has no modeled successor. Skip COMMIT on that branch.
            commit = gate(db, "COMMIT") if ok else None
            if not commit:
                assert db.in_transaction
                db.execute("ROLLBACK")
                assert value(db, "SELECT k FROM c") == 0 and counts(db) == [0, 0, 0]
            assert not db.in_transaction
            yield dict(key=key, before=before, candidate=candidate, accepted=ok, commit=commit)


def indices(default):
    for idx in ["UNIQUE INDEX i ON p(b,a)", "INDEX i ON p(b,a)",
                "UNIQUE INDEX i ON p(b,a) WHERE a>0", "UNIQUE INDEX i ON p(a)",
                "UNIQUE INDEX i ON p(b COLLATE BINARY,a)", "UNIQUE INDEX i ON p(lower(b),a)"]:
        with database(default) as db:
            db.execute("CREATE TABLE p(a INTEGER,b TEXT COLLATE NOCASE)")
            db.execute("CREATE " + idx)
            db.execute("CREATE TABLE c(a,b,FOREIGN KEY(a,b) REFERENCES p(a,b))")
            eligible = succeeds(db, "INSERT INTO c VALUES(NULL,NULL)")
            assert eligible == succeeds(db, "PRAGMA foreign_key_check")
            yield eligible


def scalars(default):
    for coll in ["binary", "nocase", "rtrim"]:
        with database(default) as db:
            db.execute(f"CREATE TABLE p(a INTEGER,b TEXT COLLATE {coll})")
            db.execute("CREATE UNIQUE INDEX i ON p(b,a)")
            db.execute("INSERT INTO p VALUES(7,'Ab'),(8,'9'),(NULL,'Ab'),(NULL,'Ab')")
            db.execute("CREATE TABLE c(a,b,FOREIGN KEY(a,b) REFERENCES p(a,b))")
            for args in product([None, 7, "0007", 8, "bad"], [None, "Ab", "aB", "Ab ", "9", 9]):
                db.execute("PRAGMA foreign_keys=OFF")
                sql = "INSERT INTO c VALUES(?,?)"
                db.execute(sql, args)
                bad = db.execute("PRAGMA foreign_key_check").fetchall()
                assert bad in ([], [("c", 1, "p", 0)])
                db.execute("DELETE FROM c")
                db.execute("PRAGMA foreign_keys=ON")
                assert accepted(db, sql, args) == (not bad), (coll, args)
                db.execute("DELETE FROM c")
                yield len(bad)


def actions(default):
    def child(db):
        return value(db, "SELECT coalesce((SELECT coalesce(k,1) FROM c),0)")

    kinds = ["NO ACTION", "RESTRICT", "CASCADE", "SET NULL", "SET DEFAULT"]
    for action, deferred, force, update in product(kinds, range(2), range(2), range(2)):
        with database(default) as db:
            timing = "DEFERRABLE INITIALLY DEFERRED" if deferred else ""
            db.execute("CREATE TABLE p(k INTEGER PRIMARY KEY)")
            db.execute(f"CREATE TABLE c(k DEFAULT 9 REFERENCES p ON DELETE {action} "
                       f"ON UPDATE {action} {timing})")
            db.execute("INSERT INTO p VALUES(7)")
            db.execute("INSERT INTO c VALUES(7)")
            db.execute("SAVEPOINT outer_sp")
            db.execute("SAVEPOINT inner_sp")
            db.execute("PRAGMA foreign_keys=OFF")
            db.execute(f"PRAGMA defer_foreign_keys={force}")
            assert value(db, "PRAGMA defer_foreign_keys") == force
            flag = value(db, "PRAGMA foreign_keys")
            ok = accepted(db, "UPDATE p SET k=8" if update else "DELETE FROM p")
            key = child(db)
            bad = len(db.execute("PRAGMA foreign_key_check").fetchall())
            inner = accepted(db, "RELEASE inner_sp")
            outer = accepted(db, "RELEASE outer_sp")
            if not outer:
                assert db.in_transaction
                db.execute("ROLLBACK TO outer_sp")
                db.execute("RELEASE outer_sp")
            yield [flag, int(ok), key, bad, int(inner), int(outer), int(not db.in_transaction),
                   child(db), value(db, "PRAGMA defer_foreign_keys")]


def names(default):
    with database(default) as db:
        db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
        for target in ("", "(id)", "(rowid)", "(_rowid_)", "(oid)"):
            db.execute(f"CREATE TABLE c(x REFERENCES p{target})")
            yield succeeds(db, "INSERT INTO c VALUES(NULL)")
            db.execute("DROP TABLE c")


def edits(default):
    with database(default) as db:
        db.execute("CREATE TABLE p(k INTEGER PRIMARY KEY)")
        db.execute("CREATE TABLE c(k REFERENCES p DEFERRABLE INITIALLY DEFERRED)")
        db.execute("BEGIN")
        db.execute("INSERT INTO c VALUES(NULL),(7),(7)")
        added = len(db.execute("PRAGMA foreign_key_check").fetchall())
        assert not accepted(db, "COMMIT")
        db.execute("INSERT INTO p VALUES(7)")
        remaining = len(db.execute("PRAGMA foreign_key_check").fetchall())
        repaired = accepted(db, "COMMIT")
        db.execute("BEGIN")
        db.execute("DELETE FROM p")
        removed = len(db.execute("PRAGMA foreign_key_check").fetchall())
        assert not accepted(db, "COMMIT")
        db.execute("ROLLBACK")
        yield [added, remaining - added, removed - remaining, int(repaired)]


def one_key(db):
    bad = sorted(row[1] for row in db.execute("PRAGMA foreign_key_check"))
    return {
        "p": [row[0] for row in db.execute("SELECT id FROM p ORDER BY id")],
        "c": list(map(list, db.execute("SELECT rowid,k FROM c ORDER BY rowid"))),
        "bad": bad, "pending": len(bad),
    }


def trace(db, statements, observe=one_key):
    observations = []
    for sql in statements:
        status = "ok"
        try:
            db.execute(sql)
        except sqlite3.IntegrityError as err:
            status = {
                "SQLITE_CONSTRAINT_FOREIGNKEY": "fk",
                "SQLITE_CONSTRAINT_TRIGGER": "restrict",
                "SQLITE_CONSTRAINT_PRIMARYKEY": "local",
                "SQLITE_CONSTRAINT_ROWID": "local",
                "SQLITE_CONSTRAINT_UNIQUE": "local",
            }[err.sqlite_errorname]
        except sqlite3.OperationalError as err:
            name = sql.split()[-1]
            if err.sqlite_errorname != "SQLITE_ERROR":
                raise
            if sql.startswith(("RELEASE ", "ROLLBACK TO ")) and str(err) == f"no such savepoint: {name}":
                status = f"missing {name.lower()}"
            elif sql.startswith("DELETE ") and str(err) == "triggers nested too deep":
                status = "depth"
            else:
                raise
        # Clean traces only. Pending is a diagnostic recount, not VDBE introspection.
        observations.append({
            "status": status, "tx": db.in_transaction,
            "force": bool(value(db, "PRAGMA defer_foreign_keys")), **observe(db),
        })
    return observations


def generated(default):
    actions = ["NO ACTION", "RESTRICT", "CASCADE", "SET NULL", "SET DEFAULT"]
    for action, deferred, force, update in product(actions, range(2), range(2), range(2)):
        with database(default) as db:
            timing = "DEFERRABLE INITIALLY DEFERRED" if deferred else ""
            db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
            db.execute(f"CREATE TABLE c(k INTEGER DEFAULT 9 REFERENCES p(id) ON DELETE {action} "
                       f"ON UPDATE {action} {timing}) STRICT")
            op = "UPDATE p SET id=8 WHERE id=7" if update else "DELETE FROM p WHERE id=7"
            yield trace(db, [
                "INSERT INTO p VALUES(7)", "INSERT INTO p VALUES(9)",
                "INSERT INTO c(rowid,k) VALUES(1,7)", "INSERT INTO c(rowid,k) VALUES(2,7)",
                "INSERT INTO c(rowid,k) VALUES(3,NULL)", "INSERT INTO c(rowid,k) VALUES(4,9)",
                "BEGIN", f"PRAGMA defer_foreign_keys={force}", "SAVEPOINT point",
                "UPDATE p SET id=7 WHERE id=7", "UPDATE p SET id=9 WHERE id=7",
                "INSERT INTO c(rowid,k) VALUES(1,NULL)", "DELETE FROM c WHERE rowid=90", op,
                "ROLLBACK TO point", "RELEASE point", op, "COMMIT",
            ])

    with database(default) as db:
        db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
        db.execute("CREATE TABLE c(k INTEGER REFERENCES p(id) DEFERRABLE INITIALLY DEFERRED) STRICT")
        yield trace(db, [
            "INSERT INTO c(rowid,k) VALUES(1,7)", "BEGIN",
            "INSERT INTO c(rowid,k) VALUES(1,7)", "INSERT INTO c(rowid,k) VALUES(2,7)",
            "COMMIT", "UPDATE c SET k=NULL WHERE rowid=1", "DELETE FROM c WHERE rowid=2",
            "UPDATE c SET k=-9 WHERE rowid=1", "COMMIT", "INSERT INTO p VALUES(-9)",
            "COMMIT", "UPDATE c SET k=42 WHERE rowid=1",
        ])
        # The input profile explicitly refuses coercion and automatic allocation.
        db.execute("INSERT INTO p VALUES(7)")
        db.execute("INSERT INTO c(rowid,k) VALUES(5,'7')")
        assert value(db, "SELECT typeof(k) FROM c WHERE rowid=5") == "integer"
        db.execute("INSERT INTO p VALUES(NULL)")
        assert value(db, "SELECT last_insert_rowid()") == 8


def timing(deferred):
    return "DEFERRABLE INITIALLY DEFERRED" if deferred else ""


def counters(db, bad, flags):
    # Partition the diagnostic recount on clean, fixed-mode traces.
    declared = sum(len(rows) for rows, deferred in zip(bad, flags, strict=True) if deferred)
    other = sum(map(len, bad)) - declared
    forced = other if value(db, "PRAGMA defer_foreign_keys") else 0
    return [other - forced, declared, forced]


def two_keys(db, action, first, second, statements):
    db.execute("CREATE TABLE p(a INTEGER,b INTEGER,UNIQUE(a,b)) STRICT")
    db.execute("CREATE TABLE c(x INTEGER DEFAULT 9,y INTEGER DEFAULT 9, "
               f"FOREIGN KEY(x,y) REFERENCES p(b,a) ON DELETE {action} ON UPDATE {action} "
               f"{timing(first)}, FOREIGN KEY(x,y) REFERENCES p(a,b) {timing(second)}) STRICT")
    # Recover FK ids by parent column order rather than assuming catalog slot order.
    ids = {parent: fk for fk, seq, _, _, parent, *_ in db.execute("PRAGMA foreign_key_list(c)")
           if seq == 0}
    assert set(ids) == {"a", "b"}

    def observe(db):
        def rows(table):
            return [[i, [x, y]] for i, x, y in db.execute(f"SELECT rowid,* FROM {table} ORDER BY rowid")]

        reports = db.execute("PRAGMA foreign_key_check").fetchall()
        assert all(c == "c" and p == "p" and fk in ids.values() for c, _, p, fk in reports)
        bad = [sorted(i for _, i, _, fk in reports if fk == ids[col]) for col in ("b", "a")]
        return {"p": rows("p"), "c": rows("c"), "bad": bad, "pending": len(reports),
                "counters": counters(db, bad, (first, second))}

    return trace(db, statements, observe)


def composite(default):
    actions = ["NO ACTION", "RESTRICT", "CASCADE", "SET NULL", "SET DEFAULT"]
    flags = list(product(range(2), repeat=4))
    for action, (first, second, force, update) in product(actions, flags):
        with database(default) as db:
            op = "UPDATE p SET a=3,b=4 WHERE rowid=1" if update else "DELETE FROM p WHERE rowid=1"
            yield two_keys(db, action, first, second, [
                "INSERT INTO p VALUES(1,2)", "INSERT INTO p VALUES(2,1)",
                "INSERT INTO p VALUES(9,9)", "INSERT INTO p VALUES(NULL,4)",
                "INSERT INTO p VALUES(NULL,4)", "INSERT INTO p VALUES(1,2)",
                "INSERT INTO c VALUES(2,1)", "INSERT INTO c VALUES(2,1)",
                "INSERT INTO c VALUES(NULL,2)", "INSERT INTO c VALUES(5,NULL)",
                "BEGIN", f"PRAGMA defer_foreign_keys={force}", "SAVEPOINT point", op,
                "ROLLBACK TO point", "RELEASE point", op, "COMMIT",
            ])
    for force in range(2):
        with database(default) as db:
            yield two_keys(db, "NO ACTION", False, True, [
                "BEGIN", f"PRAGMA defer_foreign_keys={force}",
                "INSERT INTO p VALUES(1,2)", "INSERT INTO c VALUES(2,1)",
                "UPDATE c SET x=1,y=2 WHERE rowid=1", "COMMIT", "INSERT INTO p VALUES(2,1)", "COMMIT",
            ])
    with database(default) as db:
        yield two_keys(db, "CASCADE", False, True, [
            "INSERT INTO p VALUES(1,1)", "INSERT INTO c VALUES(1,1)",
            "BEGIN", "UPDATE p SET a=1,b=2 WHERE rowid=1", "COMMIT",
            "DELETE FROM p WHERE rowid=1", "COMMIT",
        ])


def nested(default):
    for force in range(2):
        with database(default) as db:
            yield two_keys(db, "NO ACTION", False, True, [
                "BEGIN", f"PRAGMA defer_foreign_keys={force}",
                "INSERT INTO p VALUES(1,2)", "INSERT INTO c VALUES(2,1)",
                "SAVEPOINT A", "INSERT INTO c VALUES(1,2)", "SAVEPOINT a",
                "INSERT INTO p VALUES(2,1)", "SAVEPOINT b", "ROLLBACK TO A",
                "RELEASE b", "COMMIT",
            ] + (["DELETE FROM c WHERE rowid=1", "COMMIT"] if force else []) + [
                "RELEASE a", "ROLLBACK TO a", "ROLLBACK TO A", "SAVEPOINT b",
                "RELEASE a", "ROLLBACK TO b", "ROLLBACK TO a", "INSERT INTO p VALUES(2,1)",
                "COMMIT",
            ])


def outer(default):
    endings = [
        ["INSERT INTO p VALUES(2,1)", "RELEASE root"],
        ["ROLLBACK TO ROOT", "RELEASE b", "RELEASE root"],
        ["ROLLBACK"],
    ]
    for force, ending in product(range(2), endings):
        with database(default) as db:
            yield two_keys(db, "NO ACTION", False, True, [
                "INSERT INTO p VALUES(1,2)", "SAVEPOINT root",
                f"PRAGMA defer_foreign_keys={force}", "INSERT INTO c VALUES(2,1)",
                "SAVEPOINT Root", "INSERT INTO c VALUES(1,2)", "RELEASE ROOT",
                "SAVEPOINT b", "INSERT INTO p VALUES(8,9)", "RELEASE root",
                "ROLLBACK TO b", "RELEASE root",
            ] + ending + ["BEGIN", "ROLLBACK TO b", "RELEASE root", "COMMIT"])
    with database(default) as db:
        yield two_keys(db, "CASCADE", False, True, [
            "INSERT INTO p VALUES(1,1)", "INSERT INTO c VALUES(1,1)", "BEGIN",
            "SAVEPOINT a", "UPDATE p SET a=1,b=2 WHERE rowid=1", "COMMIT", "ROLLBACK",
        ])


def distinct(default):
    for p, q, force in product(range(2), repeat=3):
        with database(default) as db:
            for table in ("p", "q"):
                db.execute(f"CREATE TABLE {table}(id INTEGER PRIMARY KEY) STRICT")
            db.execute(f"CREATE TABLE c(k INTEGER, FOREIGN KEY(k) REFERENCES p(id) {timing(p)}, "
                       f"FOREIGN KEY(k) REFERENCES q(id) {timing(q)}) STRICT")
            ids = {}
            for fk, seq, name, src, dst, update, delete, _ in db.execute("PRAGMA foreign_key_list(c)"):
                assert (seq, src, dst, update, delete) == (0, "k", "id", "NO ACTION", "NO ACTION")
                assert name not in ids
                ids[name] = fk
            assert set(ids) == {"p", "q"} and ids["p"] != ids["q"]

            def observe(db):
                reports = db.execute("PRAGMA foreign_key_check").fetchall()
                assert all(c == "c" and ids[n] == fk for c, _, n, fk in reports)
                bad = [sorted(i for _, i, parent, _ in reports if parent == n) for n in ("p", "q")]
                return {"p": [i for i, in db.execute("SELECT id FROM p ORDER BY id")],
                        "q": [i for i, in db.execute("SELECT id FROM q ORDER BY id")],
                        "c": [list(r) for r in db.execute("SELECT rowid,k FROM c ORDER BY rowid")],
                        "bad": bad, "counters": counters(db, bad, (p, q))}

            yield trace(db, [
                "INSERT INTO p VALUES(7)", "INSERT INTO q VALUES(9)", "INSERT INTO c VALUES(NULL)",
                "BEGIN", f"PRAGMA defer_foreign_keys={force}", "UPDATE c SET k=7 WHERE rowid=1",
                "UPDATE c SET k=9 WHERE rowid=1", "INSERT INTO p VALUES(9)", "INSERT INTO q VALUES(7)",
                "UPDATE c SET k=7 WHERE rowid=1", "INSERT INTO c VALUES(7)",
                "DELETE FROM p WHERE id=7", "UPDATE q SET id=11 WHERE id=7", "INSERT INTO p VALUES(11)",
            ] + (["COMMIT"] if p or q or force else []) + [
                "INSERT INTO p VALUES(7)", "INSERT INTO q VALUES(7)", "DELETE FROM c WHERE rowid=2",
                "COMMIT",
            ], observe)


def chain_fixture(db):
    db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
    db.execute("CREATE TABLE m(id INTEGER PRIMARY KEY REFERENCES p(id) ON DELETE CASCADE) STRICT")
    db.execute("CREATE TABLE l(k INTEGER REFERENCES m(id) ON DELETE CASCADE) STRICT")
    db.execute("INSERT INTO p VALUES(6),(7),(8),(9)")
    db.execute("INSERT INTO m VALUES(6),(7),(8)")
    db.execute("INSERT INTO l VALUES(7),(6),(7),(NULL),(7)")


def chain_rows(db):
    counts = {"m": 0, "l": 0}
    for child, _, parent, fk in db.execute("PRAGMA foreign_key_check"):
        assert fk == 0 and parent == {"m": "p", "l": "m"}[child]
        counts[child] += 1
    return {"p": [i for i, in db.execute("SELECT id FROM p ORDER BY id")],
            "m": [i for i, in db.execute("SELECT id FROM m ORDER BY id")],
            "l": [list(r) for r in db.execute("SELECT rowid,k FROM l ORDER BY rowid")],
            "counts": [counts["m"], counts["l"]]}


def chain(default):
    for recursive, depth in product(range(2), range(3)):
        with database(default) as db:
            chain_fixture(db)
            db.execute(f"PRAGMA recursive_triggers={recursive}")
            assert value(db, "PRAGMA recursive_triggers") == recursive
            db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, depth)
            assert db.getlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH) == depth
            # Missing root, no middle, no leaves, and three leaves.
            deletes = [f"DELETE FROM p WHERE id={i}" for i in (0, 9, 8, 7)]
            yield trace(db, ["BEGIN", *deletes, "COMMIT"], chain_rows)
    with database(default) as db:
        chain_fixture(db)
        db.execute("PRAGMA foreign_keys=OFF")
        assert value(db, "PRAGMA foreign_keys") == 0
        db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, 0)
        yield trace(db, ["DELETE FROM p WHERE id=7"], chain_rows)


def boundaries(default):
    """SQLite-only controls outside the vector grids."""
    with database(default) as db:
        # Instrument a separate run at the default depth. Observe the
        # levels without asserting any order among the three siblings.
        chain_fixture(db)
        db.execute("CREATE TABLE log(level, roots, mids, leaves)")
        for table in ("p", "m", "l"):
            db.execute(f"CREATE TRIGGER observe_{table} AFTER DELETE ON {table} BEGIN "
                       f"INSERT INTO log SELECT '{table}', (SELECT count(*) FROM p WHERE id=7), "
                       "(SELECT count(*) FROM m WHERE id=7), (SELECT count(*) FROM l WHERE k=7); END")
        db.execute("DELETE FROM p WHERE id=7")
        assert db.execute("SELECT * FROM log ORDER BY rowid").fetchall() == [
            ("l", 0, 0, 2), ("l", 0, 0, 1), ("l", 0, 0, 0), ("m", 0, 0, 0), ("p", 0, 0, 0),
        ]

    with database(default) as db:
        chain_fixture(db)
        original = chain_rows(db)
        db.execute("BEGIN")
        db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, 1)
        # EXPLAIN prepares the trigger subprograms without executing the DELETE.
        assert not succeeds(db, "EXPLAIN DELETE FROM p WHERE id=0", "triggers nested too deep")
        assert not succeeds(db, "DELETE FROM p WHERE id=7", "triggers nested too deep")
        assert db.in_transaction and chain_rows(db) == original
        db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, 2)
        db.execute("DELETE FROM p WHERE id=7")
        assert value(db, "SELECT count(*) FROM l") == 2
        db.execute("ROLLBACK")
        assert chain_rows(db) == original

    with database(default) as db:
        # A storage-capacity failure during a write can lose the transaction.
        # Constrain only this in-memory database, without exhausting host space.
        db.execute("CREATE TABLE t(x)")
        pages = value(db, "PRAGMA page_count")
        assert value(db, f"PRAGMA max_page_count={pages}") == pages
        db.execute("SAVEPOINT root")
        db.execute("INSERT INTO t VALUES(1)")
        try:
            db.execute("INSERT INTO t VALUES(zeroblob(131072))")
        except sqlite3.OperationalError as err:
            assert err.sqlite_errorname == "SQLITE_FULL"
        else:
            raise AssertionError("expected a page limit failure")
        assert not db.in_transaction and value(db, "SELECT count(*) FROM t") == 0

    with database(default) as db:
        # Full rollback restores even a dirty origin. RELEASE need not detect it.
        db.execute("CREATE TABLE p(k INTEGER PRIMARY KEY)")
        db.execute("CREATE TABLE c(k REFERENCES p)")
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("INSERT INTO c VALUES(1)")
        db.execute("PRAGMA foreign_keys=ON")
        assert value(db, "PRAGMA foreign_keys") == 1
        db.execute("SAVEPOINT root")
        db.execute("INSERT INTO p VALUES(1)")
        assert db.execute("PRAGMA foreign_key_check").fetchall() == []
        db.execute("ROLLBACK")
        db.execute("SAVEPOINT root")
        db.execute("RELEASE root")
        assert db.execute("PRAGMA foreign_key_check").fetchall() == [("c", 1, "p", 0)]

    with database(default) as db:
        # These successful operations are outside Savepoint.step's profile.
        db.execute("SAVEPOINT a")
        db.execute("RELEASE a")
        assert not db.in_transaction
        db.execute("PRAGMA foreign_keys=OFF")
        assert value(db, "PRAGMA foreign_keys") == 0
        db.execute("BEGIN")
        db.execute("SAVEPOINT a")
        db.execute("RELEASE a")
        assert db.in_transaction
        db.execute("ROLLBACK")

    with database(default) as db:
        db.execute("CREATE TABLE shadow(rowid TEXT UNIQUE)")
        db.execute("CREATE TABLE c(x REFERENCES shadow(rowid))")
        db.execute("INSERT INTO shadow VALUES('named')")
        db.execute("INSERT INTO c VALUES('named')")
        db.execute("CREATE TABLE pair(a,b,PRIMARY KEY(a,b)) WITHOUT ROWID")
        db.execute("CREATE TABLE wrong(x REFERENCES pair)")
        assert not succeeds(db, "INSERT INTO wrong VALUES(NULL)")

    with database(default) as db:
        db.execute("CREATE TABLE c(id PRIMARY KEY,x REFERENCES missing) WITHOUT ROWID")
        assert not succeeds(db, "INSERT INTO c VALUES(1,NULL)", "no such table")
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("INSERT INTO c VALUES(1,NULL),(2,7)")
        db.execute("PRAGMA foreign_keys=ON")
        db.execute("BEGIN")
        db.execute("COMMIT")
        assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
        assert db.execute("PRAGMA foreign_key_check").fetchall() == [("c", None, "missing", 0)]

    with database(default) as db:
        db.execute("CREATE TABLE p(k INTEGER PRIMARY KEY)")
        db.execute("CREATE TABLE c(x REFERENCES p DEFERRABLE INITIALLY DEFERRED)")
        assert not accepted(db, "INSERT INTO c VALUES(7)")
        db.execute("BEGIN")
        db.execute("INSERT INTO c VALUES(7)")
        db.execute("SAVEPOINT s")
        db.execute("INSERT INTO p VALUES(7)")
        db.execute("ROLLBACK TO s")
        assert not accepted(db, "COMMIT") and db.in_transaction
        db.execute("RELEASE s")
        db.execute("INSERT INTO p VALUES(7)")
        db.execute("COMMIT")
        # OFF already, but an OFF assignment still clears declared debt.
        db.execute("BEGIN")
        db.execute("INSERT INTO c VALUES(9)")
        assert not accepted(db, "COMMIT")
        db.execute("PRAGMA defer_foreign_keys=OFF")
        db.execute("COMMIT")
        assert len(db.execute("PRAGMA foreign_key_check").fetchall()) == 1
        db.execute("INSERT INTO p VALUES(9)")
        db.execute("CREATE TABLE immediate(x REFERENCES p)")
        db.execute("BEGIN")
        db.execute("PRAGMA defer_foreign_keys=ON")
        db.execute("INSERT INTO c VALUES(8)")
        db.execute("INSERT INTO immediate VALUES(8)")
        assert not accepted(db, "COMMIT")
        db.execute("PRAGMA defer_foreign_keys=OFF")
        db.execute("COMMIT")
        assert len(db.execute("PRAGMA foreign_key_check").fetchall()) == 2
        db.execute("BEGIN")
        db.execute("PRAGMA defer_foreign_keys=ON")
        db.execute("ROLLBACK")
        assert value(db, "PRAGMA defer_foreign_keys") == 0

    with database(default) as db:
        db.execute("CREATE TABLE p(k PRIMARY KEY)")
        db.execute("CREATE TABLE c(x REFERENCES p DEFERRABLE INITIALLY DEFERRED)")
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("INSERT INTO c VALUES(1)")
        db.execute("PRAGMA foreign_keys=ON")
        db.execute("BEGIN")
        db.execute("INSERT INTO c VALUES(2)")
        db.execute("DELETE FROM c WHERE x=1")
        db.execute("COMMIT")
        assert db.execute("PRAGMA foreign_key_check").fetchall() == [("c", 2, "p", 0)]

    # An AFTER trigger can repair immediate NO ACTION within the statement.
    for action in ["NO ACTION", "RESTRICT"]:
        with database(default) as db:
            db.execute("CREATE TABLE p(k INTEGER PRIMARY KEY)")
            db.execute(f"CREATE TABLE c(x REFERENCES p ON DELETE {action})")
            db.execute("CREATE TRIGGER repair AFTER DELETE ON p "
                       "BEGIN INSERT INTO p VALUES(old.k); END")
            db.execute("INSERT INTO p VALUES(1)")
            db.execute("INSERT INTO c VALUES(1)")
            assert accepted(db, "DELETE FROM p") == (action == "NO ACTION")
            assert value(db, "SELECT count(*) FROM p") == 1

    with database(default) as db:
        db.execute("PRAGMA recursive_triggers=OFF")
        db.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,p REFERENCES t ON DELETE CASCADE)")
        db.execute("INSERT INTO t VALUES(1,NULL),(2,1),(3,2)")
        depth = db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, 1)
        assert not succeeds(db, "DELETE FROM t WHERE id=1", "triggers nested too deep")
        assert value(db, "SELECT count(*) FROM t") == 3
        db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, depth)
        db.execute("DELETE FROM t WHERE id=1")
        assert value(db, "SELECT count(*) FROM t") == 0


def siblings(default, fixture):
    """Compare each SQLite clause order with both computed Lean action orders."""
    assert [(case["id"], case["depth"]) for case in fixture["cases"]] == list(
        product([1, 3, 99], [0, 1]))
    for order, recursive, case in product(
            [("a,b", "b,a"), ("b,a", "a,b")], [0, 1], fixture["cases"]):
        depth = case["depth"]
        attempts = [case["forwardFirst"], case["reverseFirst"]]
        with database(default) as db:
            db.execute(f"PRAGMA recursive_triggers={recursive}")
            assert value(db, "PRAGMA recursive_triggers") == recursive
            db.execute("CREATE TABLE p(a INTEGER,b INTEGER,UNIQUE(a,b)) STRICT")
            clauses = ",".join(f"FOREIGN KEY(x,y) REFERENCES p({key}) ON DELETE CASCADE"
                               for key in order)
            db.execute(f"CREATE TABLE c(x INTEGER,y INTEGER,{clauses}) STRICT")
            # Diagnostic IDs reverse the clauses. Identify each edge by its paired columns.
            listed = sorted(row[:7] for row in db.execute("PRAGMA foreign_key_list(c)"))
            assert listed == [(i, j, "p", "xy"[j], col, "NO ACTION", "CASCADE")
                              for i, key in enumerate(reversed(order))
                              for j, col in enumerate(key.split(","))]
            db.executemany("INSERT INTO p(rowid,a,b) VALUES(?,?,?)", fixture["p"])
            db.executemany("INSERT INTO c(rowid,x,y) VALUES(?,?,?)", fixture["c"])
            assert not list(db.execute("PRAGMA foreign_key_check"))
            db.execute("BEGIN")
            assert value(db, "PRAGMA defer_foreign_keys") == 0
            db.setlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH, depth)
            assert db.getlimit(sqlite3.SQLITE_LIMIT_TRIGGER_DEPTH) == depth
            sql = f"DELETE FROM p WHERE rowid={case['id']}"
            if depth == 0:
                assert attempts == ["depth", "depth"]
                for probe in ("EXPLAIN " + sql, sql):
                    assert not succeeds(db, probe, "triggers nested too deep")
                db.execute("ROLLBACK")
                continue
            before = db.total_changes
            db.execute(sql)
            assert db.in_transaction
            for result in attempts:
                # These are model checks. SQLite's internal counters are not observed.
                assert result["events"] == [[False, 0], [False, 0]]
                assert result["pending"] == 0 and result["commit"] is True
                # total_changes includes FK actions. A shared hit contributes once.
                assert db.total_changes - before == sum(
                    len(fixture[t]) - len(result[t]) for t in ("p", "c"))
                for table in ("p", "c"):
                    actual = list(db.execute(f"SELECT rowid,* FROM {table} ORDER BY rowid"))
                    assert actual == sorted(map(tuple, result[table])), (order, case, table, actual)
            assert not list(db.execute("PRAGMA foreign_key_check"))
            db.execute("COMMIT")
            assert not db.in_transaction


def main():
    vectors = json.loads(Path(sys.argv[1]).read_text())
    default = int(sys.argv[2])
    vectors.update(json.loads(Path(sys.argv[3]).read_text()))
    for cases in (names, indices, scalars, actions, edits, generated, composite, nested, outer, distinct, chain):
        key = cases.__name__
        expected = vectors[key]
        for i, (lean, sqlite) in enumerate(zip(expected, cases(default), strict=True)):
            if cases in (generated, composite, nested, outer, distinct, chain):
                for step, (left, right) in enumerate(zip(lean, sqlite, strict=True)):
                    assert left == right, (key, i, step, left, right)
            else:
                assert lean == sqlite, (key, i, lean, sqlite)
        print(f"default={default}: {len(expected)} {key} agree")
    boundaries(default)
    print(f"default={default}: SQLite boundary controls passed")
    observed = list(statements(default))
    assert observed == vectors["statements"], (observed, vectors["statements"])
    print(f"default={default}: {len(observed)} three-edge statement gates agree")
    siblings(default, vectors["siblings"])
    print(f"default={default}: 12 sibling cascades and 12 depth controls agree with both candidates")


if __name__ == "__main__":
    main()
