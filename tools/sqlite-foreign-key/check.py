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


def text_nocase(default, vectors):
    parent = "CREATE TABLE p(k TEXT COLLATE NOCASE UNIQUE) STRICT"
    child = "CREATE TABLE c(x TEXT COLLATE RTRIM REFERENCES p(k)) STRICT"
    assert len(vectors) == 8
    for case in vectors:
        with database(default) as db:
            assert value(db, "PRAGMA encoding") == "UTF-8"
            db.execute(parent)
            db.execute(child)
            assert list(db.execute("PRAGMA index_list(p)")) == [
                (0, "sqlite_autoindex_p_1", 1, "u", 0)]
            terms = [r for r in db.execute("PRAGMA index_xinfo(sqlite_autoindex_p_1)") if r[5]]
            assert terms == [(0, 0, "k", 0, "NOCASE", 1)]
            assert list(db.execute("PRAGMA foreign_key_list(c)")) == [
                (0, 0, "p", "x", "k", "NO ACTION", "NO ACTION", "NONE")]
            db.executemany("INSERT INTO p VALUES(?)", ((k,) for k in case["parents"]))
            # Seed even unsatisfied populations. Re-enable outside a transaction.
            db.execute("PRAGMA foreign_keys=OFF")
            assert value(db, "PRAGMA foreign_keys") == 0
            db.executemany("INSERT INTO c(rowid,x) VALUES(?,?)", enumerate(case["children"], 1))
            db.execute("PRAGMA foreign_keys=ON")
            assert value(db, "PRAGMA foreign_keys") == 1
            bad = sorted(db.execute("PRAGMA foreign_key_check(c)"))
            assert bad == [("c", i, "p", 0) for i in case["bad"]], case
            assert case["count"] == len(bad) and case["holds"] == (not bad), case
    with database(default) as db:
        db.execute(parent)
        db.execute("INSERT INTO p VALUES(NULL),(NULL),('Ab')")
        try:
            db.execute("INSERT INTO p VALUES('aB')")
        except sqlite3.IntegrityError as err:
            assert err.sqlite_errorname == "SQLITE_CONSTRAINT_UNIQUE"
        else:
            raise AssertionError("NOCASE duplicate parent accepted")
    with database(default) as db:
        db.execute("CREATE TABLE p(k TEXT COLLATE NOCASE) STRICT")
        db.execute("CREATE UNIQUE INDEX i ON p(k COLLATE BINARY)")
        db.execute(child)
        db.execute("PRAGMA foreign_keys=OFF")
        db.execute("INSERT INTO c VALUES(NULL)")
        db.execute("PRAGMA foreign_keys=ON")
        assert not succeeds(db, "PRAGMA foreign_key_check(c)")
        assert not succeeds(db, "INSERT INTO c VALUES(NULL)")

    # Outside the theorem. Exclusion does not predict a SQLite refusal.
    with database(default) as db:
        db.execute(parent)
        db.execute(child)
        db.execute("INSERT INTO p VALUES(?),(CAST(x'ff' AS TEXT))", ("A\0x",))
        db.execute("INSERT INTO c VALUES(?),(CAST(x'ff' AS TEXT))", ("a\0y",))
        assert not list(db.execute("PRAGMA foreign_key_check(c)"))
    with database(default) as db:
        db.execute(parent)
        db.execute("CREATE TABLE c(x ANY COLLATE RTRIM REFERENCES p(k)) STRICT")
        db.execute("INSERT INTO p VALUES('7')")
        db.execute("INSERT INTO c VALUES(7)")
        assert value(db, "SELECT typeof(x) FROM c") == "integer"
        assert not list(db.execute("PRAGMA foreign_key_check(c)"))
    with database(default) as db:
        db.execute("CREATE TABLE p(k TEXT, PRIMARY KEY(k COLLATE NOCASE)) STRICT")
        db.execute("INSERT INTO p VALUES('Ab')")
        db.execute("CREATE TABLE implicit(x TEXT REFERENCES p) STRICT")
        db.execute("INSERT INTO implicit VALUES('aB')")
        db.execute(child)
        assert not succeeds(db, "INSERT INTO c VALUES(NULL)")
    with database(default) as db:
        db.execute(parent)
        db.execute("CREATE UNIQUE INDEX extra ON p(k)")
        db.execute(child)
        db.execute("INSERT INTO p VALUES('Ab')")
        db.execute("INSERT INTO c VALUES('aB')")
        assert not list(db.execute("PRAGMA foreign_key_check(c)"))


def any_to_text(default, vectors):
    assert len(vectors) == 9
    disagreements = set()
    for case in vectors:
        with database(default) as db:
            assert value(db, "PRAGMA encoding") == "UTF-8"
            db.execute("CREATE TABLE p(k TEXT COLLATE NOCASE UNIQUE) STRICT")
            db.execute("CREATE TABLE c(x ANY COLLATE RTRIM REFERENCES p(k)) STRICT")
            db.executemany("INSERT INTO p VALUES(?)", ((k,) for k in case["parents"]))
            db.execute("PRAGMA foreign_keys=OFF")
            assert value(db, "PRAGMA foreign_keys") == 0
            db.executemany("INSERT INTO c(rowid,x) VALUES(?,?)", enumerate(case["children"], 1))
            db.execute("PRAGMA foreign_keys=ON")
            assert value(db, "PRAGMA foreign_keys") == 1
            bad = sorted(db.execute("PRAGMA foreign_key_check(c)"))
            assert bad == [("c", i, "p", 0) for i in case["bad"]], case
            assert case["count"] == len(bad) and case["holds"] == (not bad), case
            classes = {str: "text", int: "integer", type(None): "null"}
            assert list(db.execute("SELECT x,typeof(x) FROM c ORDER BY rowid")) == [
                (x, classes[type(x)]) for x in case["children"]]
            rendered = db.execute("SELECT CAST(x AS TEXT) FROM c WHERE typeof(x)='integer' "
                                  "ORDER BY rowid")
            assert [s for s, in rendered] == case["renderings"]
            # Test plain column equality independently of the FK oracle.
            for rowid, x, left, right in db.execute(
                    "SELECT c.rowid,x,p.k=c.x,c.x=p.k FROM p CROSS JOIN c "
                    "WHERE typeof(x)='integer' AND p.k=CAST(c.x AS TEXT)"):
                assert (left, right) == (0, 0) and rowid not in case["bad"]
                disagreements.add(x)
    assert disagreements == {0, 7, -7, -(2**63), 2**63 - 1}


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
    for cases in (names, indices, scalars, actions):
        key = cases.__name__
        expected = vectors[key]
        for i, (lean, sqlite) in enumerate(zip(expected, cases(default), strict=True)):
            assert lean == sqlite, (key, i, lean, sqlite)
        print(f"default={default}: {len(expected)} {key} agree")
    boundaries(default)
    print(f"default={default}: SQLite boundary controls passed")
    text_nocase(default, vectors["textNoCase"])
    print(f"default={default}: 8 NOCASE populations agree and boundary controls passed")
    any_to_text(default, vectors["anyToText"])
    print(f"default={default}: 9 ANY-to-TEXT populations agree and 5 equality contrasts passed")


if __name__ == "__main__":
    main()
