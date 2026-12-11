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


def trace(db, statements):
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
            }[err.sqlite_errorname]
        bad = sorted(row[1] for row in db.execute("PRAGMA foreign_key_check"))
        observations.append({
            "status": status, "tx": db.in_transaction,
            "force": bool(value(db, "PRAGMA defer_foreign_keys")),
            "p": [row[0] for row in db.execute("SELECT id FROM p ORDER BY id")],
            "c": list(map(list, db.execute("SELECT rowid,k FROM c ORDER BY rowid"))),
            # Clean traces only. This is a diagnostic recount, not VDBE introspection.
            "bad": bad, "pending": len(bad),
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


def boundaries(default):
    """SQLite-only controls outside the vector grids."""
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


def main():
    vectors = json.loads(Path(sys.argv[1]).read_text())
    default = int(sys.argv[2])
    vectors["generated"] = json.loads(Path(sys.argv[3]).read_text())
    for cases in (names, indices, scalars, actions, edits, generated):
        key = cases.__name__
        expected = vectors[key]
        for i, (lean, sqlite) in enumerate(zip(expected, cases(default), strict=True)):
            assert lean == sqlite, (key, i, lean, sqlite)
        print(f"default={default}: {len(expected)} {key} agree")
    bound_writes(default, json.loads(Path(sys.argv[4]).read_text()))
    print(f"default={default}: 24 bound writes agree, 24 policy mismatches distinguished")
    boundaries(default)
    print(f"default={default}: SQLite boundary controls passed")


if __name__ == "__main__":
    main()
