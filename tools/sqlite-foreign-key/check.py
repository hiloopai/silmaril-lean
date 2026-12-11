"""Compare Lean vectors with a freshly compiled, dynamically loaded amalgamation."""
from contextlib import closing
from itertools import permutations, product
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


def value(db, sql):
    return db.execute(sql).fetchone()[0]


def database(default, path=":memory:"):
    # No implicit BEGIN, statement cache, or executescript-induced COMMIT in a trace.
    db = sqlite3.connect(path, isolation_level=None, cached_statements=0)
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
            if (not sql.startswith(("RELEASE ", "ROLLBACK TO "))
                    or err.sqlite_errorname != "SQLITE_ERROR"
                    or str(err) != f"no such savepoint: {name}"):
                raise
            status = f"missing {name.lower()}"
        # Clean traces only. Pending is a diagnostic recount, not VDBE introspection.
        observations.append({
            "status": status, "tx": db.in_transaction,
            "force": bool(value(db, "PRAGMA defer_foreign_keys")), **observe(db),
        })
    return observations


def autocommit(default):
    seed = ["INSERT INTO p VALUES(7)", "INSERT INTO p VALUES(8)",
            "INSERT INTO c(rowid,k) VALUES(1,7)"]
    spare = "DELETE FROM p WHERE id=8"
    referenced = "DELETE FROM p WHERE id=7"
    for commands, outcomes in [
        ([spare], ["ok"]),
        ([referenced], ["fk"]),
        (["BEGIN", spare, "COMMIT"], ["ok", "ok", "ok"]),
        (["BEGIN", referenced, "COMMIT", "INSERT INTO p VALUES(7)", "COMMIT"],
         ["ok", "ok", "fk", "ok", "ok"]),
    ]:
        with database(default) as db:
            db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
            db.execute("CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE NO ACTION "
                       "DEFERRABLE INITIALLY DEFERRED) STRICT")
            steps = trace(db, seed + commands)
            assert [s["status"] for s in steps] == ["ok"] * len(seed) + outcomes
            yield steps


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


def boundaries(default):
    """SQLite-only controls outside the vector grids."""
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


def bound_writes(default, expected):
    """Vary one policy field without changing table names or paired columns."""
    actions = ["NO ACTION", "CASCADE"]
    statements = ["INSERT INTO c VALUES(7)", "DELETE FROM p WHERE id=7", "UPDATE p SET id=8 WHERE id=7"]
    predictions = {}
    for flags, probes in zip(product(range(2), repeat=3), expected, strict=True):
        deferred, delete, update = flags
        timing = "DEFERRABLE INITIALLY DEFERRED" if deferred else ""
        predictions[flags] = probes
        for i, (sql, lean) in enumerate(zip(statements, probes, strict=True)):
            with database(default) as db:
                db.execute("CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT")
                db.execute(f"CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE {actions[delete]} "
                           f"ON UPDATE {actions[update]} {timing}) STRICT")
                # Same metadata for both timings. This PRAGMA supplies actions only.
                assert db.execute("PRAGMA foreign_key_list(c)").fetchall() == [
                    (0, 0, "p", "k", "id", actions[update], actions[delete], "NONE")]
                assert value(db, "PRAGMA defer_foreign_keys") == 0
                if i != 0:
                    db.execute("INSERT INTO p VALUES(7)")
                    db.execute("INSERT INTO c VALUES(7)")
                db.execute("BEGIN")
                sqlite = {
                    "status": "ok" if accepted(db, sql) else "fk",
                    "p": [key for key, in db.execute("SELECT id FROM p")],
                    "c": [key for key, in db.execute("SELECT k FROM c")],
                    "holds": not db.execute("PRAGMA foreign_key_check").fetchall(),
                    "commit": accepted(db, "COMMIT"),
                }
                assert lean == sqlite, (flags, sql, lean, sqlite)
    # Each rejected cache would predict a different result on its witness.
    for (t, d, u), probes in predictions.items():
        for i, wrong in enumerate([(1 - t, d, u), (t, 1 - d, u), (t, d, 1 - u)]):
            assert probes[i] != predictions[wrong][i], (t, d, u, wrong)


def image_state(db):
    return {
        "p": [v for v, in db.execute("SELECT id FROM p ORDER BY id")],
        "c": [list(row) for row in db.execute("SELECT rowid,k FROM c ORDER BY rowid")],
        "holds": not db.execute("PRAGMA foreign_key_check").fetchall(),
    }


def image_probe(default, file, sql):
    # A fresh in-memory copy for each statement. Never change the closed input.
    with database(default) as db:
        db.deserialize(file.read_bytes())
        assert value(db, "PRAGMA foreign_keys") == 1
        assert value(db, "PRAGMA defer_foreign_keys") == 0
        db.execute("BEGIN")
        return {"accepted": accepted(db, sql), "state": image_state(db),
                "commit": accepted(db, "COMMIT")}


def image_cases(default, folder):
    parent = "CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT"
    actions = ["NO ACTION", "RESTRICT", "CASCADE", "SET NULL", "SET DEFAULT"]
    probes = ["INSERT INTO c(rowid,k) VALUES(77,99)", "DELETE FROM p WHERE id=7",
              "UPDATE p SET id=8 WHERE id=7"]
    # Both creation orders at a fixed policy, then an existing orphan.
    policies = list(product((False, True), actions, actions))
    cases = [(p, i % 2, False) for i, p in enumerate(policies)]
    cases += [(policies[0], 1, False), (policies[0], 0, True)]
    for i, ((deferred, delete, update), reverse, orphan) in enumerate(cases):
        file = folder / f"{i}.db"
        timing = "DEFERRABLE INITIALLY DEFERRED" if deferred else ""
        child = (f"CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE {delete} "
                 f"ON UPDATE {update} {timing}) STRICT")
        with database(default, file) as db:
            assert value(db, "PRAGMA journal_mode=DELETE") == "delete"
            for stmt in ([child, parent] if reverse else [parent, child]):
                db.execute(stmt)
            db.execute("INSERT INTO p VALUES(-9223372036854775808),(7),(9223372036854775807)")
            db.execute("INSERT INTO c(rowid,k) VALUES(-3,-9223372036854775808),(1,7),"
                       "(2,7),(3,NULL),(4,NULL),(5,9223372036854775807)")
            if orphan:
                db.execute("PRAGMA foreign_keys=OFF")
                db.execute("INSERT INTO c(rowid,k) VALUES(77,99)")
                db.execute("PRAGMA foreign_keys=ON")
                assert db.execute("PRAGMA foreign_key_check").fetchall() == [("c", 77, "p", 0)]
            assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            assert db.execute("PRAGMA foreign_key_list(c)").fetchall() == [
                (0, 0, "p", "k", "id", update, delete, "NONE")]
            rows = db.execute("SELECT name,sql,rootpage FROM main.sqlite_schema "
                              "ORDER BY name COLLATE BINARY").fetchall()
            expected = {
                "sources": [[n, sql] for n, sql, _ in rows], "roots": [r for _, _, r in rows],
                "state": image_state(db), "deferred": deferred, "delete": delete, "update": update,
            }
        expected["probes"] = [] if orphan else [image_probe(default, file, op) for op in probes]
        yield file, expected

    # All valid SQLite databases. Extra objects must never be filtered out.
    bare = "CREATE TABLE c(k INTEGER REFERENCES p(id) ON DELETE NO ACTION ON UPDATE NO ACTION ) STRICT"
    for tag, statements in [
        ("spacing", [parent, bare.replace(" )", ")")]),
        ("missing", [parent]),
        ("extra", [parent, bare, "CREATE TABLE q(x)"]),
        ("nullsql", [parent, bare.replace("k INTEGER", "k INTEGER UNIQUE")]),
        ("view", [parent, bare, "CREATE VIEW v AS SELECT * FROM c"]),
    ]:
        file = folder / f"{tag}.db"
        with database(default, file) as db:
            for stmt in statements:
                db.execute(stmt)
            assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            if tag == "nullsql":
                assert value(db, "SELECT count(*) FROM sqlite_schema WHERE sql IS NULL") == 1
        yield file, "physical catalog refusal" if tag == "view" else "profile refusal"


def images(default):
    with TemporaryDirectory() as tmp:
        fixtures = list(image_cases(default, Path(tmp)))
        driver = Path(__file__).with_name("ImageVectors.lean")
        output = subprocess.check_output(
            ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             "--run", driver, *(file for file, _ in fixtures)], text=True)
        for (file, expected), line in zip(fixtures, output.splitlines(), strict=True):
            actual = json.loads(line)
            if isinstance(actual, dict):
                # Preserve the initial traversal order. Edits can reorder rows.
                for probe in actual["probes"]:
                    for table in ("c", "p"):
                        probe["state"][table].sort()
            assert actual == expected, (file.name, actual, expected)
    print(f"default={default}: 52 snapshots and 153 write/commit probes agree, 5 refusals")


def distinct_image_state(db):
    return {
        "p": [v for v, in db.execute("SELECT id FROM p ORDER BY id")],
        "q": [v for v, in db.execute("SELECT id FROM q ORDER BY id")],
        "c": [list(row) for row in db.execute("SELECT rowid,k FROM c ORDER BY rowid")],
        "bad": sorted(map(list, db.execute("PRAGMA foreign_key_check"))),
    }


def distinct_image_cases(default):
    parents = {n: f"CREATE TABLE {n}(id INTEGER PRIMARY KEY) STRICT" for n in "pq"}
    ops = ["INSERT INTO c(rowid,k) VALUES(77,9)", "INSERT INTO c(rowid,k) VALUES(77,8)",
           "INSERT INTO c(rowid,k) VALUES(77,99)", "DELETE FROM p WHERE id=7",
           "DELETE FROM q WHERE id=7", "INSERT INTO c(rowid,k) VALUES(77,7)"]
    orders = list(permutations("cpq"))
    timings = list(product((False, True), repeat=2))
    # Hold roots fixed across clean swaps. Dirty controls cover the last two orders.
    cases = [(o, p, q, False, orders[i])
             for o in ("pq", "qp") for i, (p, q) in enumerate(timings)]
    cases += [(o, False, True, True, creation)
              for o, creation in zip(("pq", "qp"), orders[4:], strict=True)]
    for order, p, q, dirty, creation in cases:
        deferred = {"p": p, "q": q}
        clauses = [f"FOREIGN KEY(k) REFERENCES {n}(id) {timing(deferred[n])}" for n in order]
        ddl = dict(parents, c="CREATE TABLE c(k INTEGER, " + ", ".join(clauses) + ") STRICT")
        with database(default) as db:
            db.execute("PRAGMA page_size=512")
            for n in creation:
                db.execute(ddl[n])
            db.execute("INSERT INTO p VALUES(7),(8)")
            db.execute("INSERT INTO q VALUES(7),(9)")
            db.execute("INSERT INTO c(rowid,k) VALUES(-1,NULL),(1,7),(2,7)")
            if dirty:
                db.execute("PRAGMA foreign_keys=OFF")
                db.execute("INSERT INTO c VALUES(8),(9),(99)")
                db.execute("PRAGMA foreign_keys=ON")
            image = db.serialize()

        # Reload the serialized schema. PRAGMA supplies ids but omits timing.
        with database(default) as db:
            db.deserialize(image)
            assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            listed = db.execute("PRAGMA foreign_key_list(c)").fetchall()
            assert listed == [(j, 0, n, "k", "id", "NO ACTION", "NO ACTION", "NONE")
                              for j, n in enumerate(reversed(order))]
            ids = {r[2]: r[0] for r in listed}
            rows = db.execute("SELECT name,sql,rootpage FROM main.sqlite_schema "
                              "ORDER BY name COLLATE BINARY").fetchall()
            expected = {
                "sources": [[n, sql] for n, sql, _ in rows], "roots": [r for _, _, r in rows],
                "declarations": [[n, deferred[n]] for n in order], "ids": [ids[n] for n in "pq"],
                "state": distinct_image_state(db), "probes": [], "auto": [],
            }
            assert len(expected["state"]["bad"]) == (4 if dirty else 0)
        if not dirty:
            for j in (1, 5):
                # Inspect the candidate independently of the enabled write.
                with database(default) as db:
                    db.deserialize(image)
                    db.execute("PRAGMA foreign_keys=OFF")
                    assert value(db, "PRAGMA foreign_keys") == 0
                    db.execute(ops[j])
                    bad = distinct_image_state(db)["bad"]
                    assert bad == ([["c", 77, "q", ids["q"]]] if j == 1 else [])
                with database(default) as db:
                    db.deserialize(image)
                    assert value(db, "PRAGMA foreign_keys") == 1
                    assert value(db, "PRAGMA defer_foreign_keys") == 0
                    ok = accepted(db, ops[j])
                    assert ok == (j == 5) and not db.in_transaction
                    expected["auto"].append({
                        "edges": [[deferred[n], sum(r[2] == n for r in bad)] for n in "pq"],
                        "result": distinct_image_state(db) if ok else "fk refusal",
                    })
            for j, sql in enumerate(ops):
                with database(default) as db:
                    db.deserialize(image)
                    assert value(db, "PRAGMA foreign_keys") == 1
                    assert value(db, "PRAGMA defer_foreign_keys") == 0
                    db.execute("BEGIN")
                    ok = accepted(db, sql)
                    assert ok == [p, q, p and q, p, q, True][j]
                    state = distinct_image_state(db)
                    commit = accepted(db, "COMMIT")
                    assert db.in_transaction == (not commit)
                    if ok:
                        expected["probes"].append({"state": state, "commit": commit})
                    else:
                        expected["probes"].append("fk refusal")
                        # SQLite-only continuation. The model returned no successor.
                        # Missing both parents, mixed timing, deferred clause last:
                        # unchanged rows and no diagnostics, yet COMMIT fails.
                        assert state == expected["state"]
                        blocked = j == 2 and p != q and deferred[order[-1]]
                        assert commit == (not blocked), (order, deferred, sql)
                        if blocked:
                            db.execute("ROLLBACK")
                            db.execute("BEGIN")
                            db.execute("COMMIT")
        yield image, expected

    # Valid SQLite declarations. Never discard duplicates, extra objects or actions.
    bare = "CREATE TABLE c(k INTEGER, FOREIGN KEY(k) REFERENCES p(id) , FOREIGN KEY(k) REFERENCES q(id) ) STRICT"
    for child, extra, permits_8 in [
        (bare.replace("q(id)", "p(id)"), [], True),
        (bare.replace("q(id)", "q(id) ON DELETE CASCADE"), [], False),
        (bare.replace(", FOREIGN KEY(k) REFERENCES q(id) ", ""), [], True),
        (bare, ["CREATE TABLE r(id)"], False),
    ]:
        with database(default) as db:
            db.execute("PRAGMA page_size=512")
            for sql in [*parents.values(), child, *extra]:
                db.execute(sql)
            assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            assert db.execute("PRAGMA foreign_key_check").fetchall() == []
            image = db.serialize()
            db.execute("INSERT INTO p VALUES(8)")
            # Omitting q or replacing it with another p makes this write legal.
            assert accepted(db, ops[1]) == permits_8
            yield image, "profile refusal"


def distinct_images(default):
    cases = list(distinct_image_cases(default))
    driver = Path(__file__).with_name("DistinctImageVectors.lean")
    observations = subprocess.check_output(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run", driver],
        input="".join(json.dumps(list(image)) + "\n" for image, _ in cases), text=True)
    for i, ((_, expected), line) in enumerate(zip(cases, observations.splitlines(), strict=True)):
        actual = json.loads(line)
        if isinstance(actual, dict):
            # Compare diagnostic tuples as bags, retaining the actual id.
            actual["state"]["bad"].sort()
            for probe in actual["auto"]:
                if isinstance(probe["result"], dict):
                    for rows in probe["result"].values():
                        rows.sort()
            for probe in actual["probes"]:
                if isinstance(probe, dict):
                    for rows in probe["state"].values():
                        rows.sort()
        assert actual == expected, (i, actual, expected)
    print(f"default={default}: 10 distinct-parent images, 26 successors with commit checks, 22 FK refusals, 4 profile refusals")
    print(f"default={default}: SQLite alone blocked commit after 2 rejected double misses")
    print(f"default={default}: 8 second-edge autocommit refusals and 8 clean completions agree")


def main():
    vectors = json.loads(Path(sys.argv[1]).read_text())
    default = int(sys.argv[2])
    vectors.update(json.loads(Path(sys.argv[3]).read_text()))
    for cases in (names, indices, scalars, actions, edits, generated, autocommit, composite, nested, outer, distinct):
        key = cases.__name__
        expected = vectors[key]
        for i, (lean, sqlite) in enumerate(zip(expected, cases(default), strict=True)):
            if cases in (generated, autocommit, composite, nested, outer, distinct):
                for step, (left, right) in enumerate(zip(lean, sqlite, strict=True)):
                    assert left == right, (key, i, step, left, right)
            else:
                assert lean == sqlite, (key, i, lean, sqlite)
        print(f"default={default}: {len(expected)} {key} agree")
    bound_writes(default, json.loads(Path(sys.argv[4]).read_text()))
    print(f"default={default}: 24 bound writes agree, 24 policy mismatches distinguished")
    images(default)
    distinct_images(default)
    boundaries(default)
    print(f"default={default}: SQLite boundary controls passed")


if __name__ == "__main__":
    main()
