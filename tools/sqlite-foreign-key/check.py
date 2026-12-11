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


def main():
    vectors = json.loads(Path(sys.argv[1]).read_text())
    default = int(sys.argv[2])
    for cases in (names, indices, scalars, actions, edits):
        key = cases.__name__
        expected = vectors[key]
        for i, (lean, sqlite) in enumerate(zip(expected, cases(default), strict=True)):
            assert lean == sqlite, (key, i, lean, sqlite)
        print(f"default={default}: {len(expected)} {key} agree")
    boundaries(default)
    print(f"default={default}: SQLite boundary controls passed")
    observed = list(statements(default))
    assert observed == vectors["statements"], (observed, vectors["statements"])
    print(f"default={default}: {len(observed)} three-edge statement gates agree")


if __name__ == "__main__":
    main()
