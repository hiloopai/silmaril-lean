"""Follow a mixed FK refusal in disposable in-memory copies of the same image."""
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

from check import database, distinct_image_cases, distinct_image_state, value


MARK = "INSERT INTO c(rowid,k) VALUES(70,7)"
MISS = "INSERT INTO c(rowid,k) VALUES(77,99)"


def refused(db, sql):
    try:
        db.execute(sql)
    except sqlite3.IntegrityError as err:
        assert err.sqlite_errorcode == sqlite3.SQLITE_CONSTRAINT_FOREIGNKEY
    else:
        raise AssertionError(f"expected FK error on {sql}")


def program(db, case):
    # Verify the missing-key branch and associate each check with its actual root.
    code = list(db.execute("EXPLAIN " + MISS))
    roots = dict(zip("cpq", case["roots"], strict=True))
    checks = [row for row in code if row[1] == "OpenRead"]
    for row, (n, deferred) in zip(checks, reversed(case["declarations"]), strict=True):
        addr, _, cursor, root = row[:4]
        assert root == roots[n]
        branch = code[addr + 1]
        assert branch[1:3] == ("NotExists", cursor)
        target = code[branch[3]]
        assert target[1:4] == (("FkCounter", 1, 1) if deferred else ("Halt", 787, 2))
        assert target[0] < next(r[0] for r in code if r[1] == "Insert")
    for sql, args in [("BEGIN", (0, 0)), ("COMMIT", (1, 0)), ("ROLLBACK", (1, 1))]:
        assert [r[2:4] for r in db.execute("EXPLAIN " + sql) if r[1] == "AutoCommit"] == [args]


def trace(db, case, model, path):
    origin = case["state"]
    dirty = bool(origin["bad"])
    deferred_last = case["declarations"][-1][1]
    events = []

    def observe(event, tx, debt):
        assert db.in_transaction == tx
        # Read-only queries. Assigning defer_foreign_keys=OFF would clear counters.
        assert value(db, "PRAGMA foreign_keys") == 1
        assert value(db, "PRAGMA defer_foreign_keys") == 0
        flag = value(db, "SELECT test_fk_status()")
        assert flag == int(debt)
        state = distinct_image_state(db)
        events.append((event, tx, flag, state))
        return state

    program(db, case)
    db.execute("BEGIN")
    assert observe("BEGIN", True, False) == origin
    if path == "debt":
        # A successful statement with one genuine violation has a modeled successor.
        key = 9 if dict(case["declarations"])["p"] else 8
        db.execute("INSERT INTO c(rowid,k) VALUES(71,?)", (key,))
        assert observe("deferred insert", True, True) == model["debt"]
        refused(db, "COMMIT")
        assert observe("COMMIT refused", True, True) == model["debt"]
    else:
        before = origin
        if path == "direct":
            db.execute(MARK)
            before = observe("valid insert", True, False)
            assert before["c"] == origin["c"] + [[70, 7]]
            if not dirty:
                assert before == model["marked"]
        refused(db, MISS)
        # SQLite only. No modeled successor or inferred counter value.
        assert observe("insert refused", True, deferred_last) == before
        if path == "commit":
            if deferred_last:
                refused(db, "COMMIT")
                assert observe("COMMIT refused", True, True) == origin
            else:
                db.execute("COMMIT")
                assert observe("COMMIT accepted", False, False) == origin

    if db.in_transaction:
        db.execute("ROLLBACK")
        assert observe("ROLLBACK", False, False) == origin
    db.execute("BEGIN")
    assert observe("new BEGIN", True, False) == origin
    if dirty:
        # SQLite can commit with old orphans. Client admission must decline tracking.
        assert model == "untracked origin"
        db.execute("COMMIT")
        assert observe("empty COMMIT", False, False) == origin
    else:
        assert origin == model["restored"]
        db.execute(MARK)
        db.execute("COMMIT")
        assert observe("valid insert and COMMIT", False, False) == model["committed"]
    return events


def run(default, extension):
    cases = [(image, case) for image, case in distinct_image_cases(default)
             if isinstance(case, dict) and case["declarations"][0][1] != case["declarations"][1][1]]
    driver = Path(__file__).with_name("DistinctImageVectors.lean")
    observations = subprocess.check_output(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", driver, "--restart"],
        input="".join(json.dumps(list(raw)) + "\n" for raw, _ in cases), text=True)
    traces = []
    for (image, case), line in zip(cases, observations.splitlines(), strict=True):
        model = json.loads(line)
        if isinstance(model, dict):
            for state in model.values():
                for rows in state.values():
                    rows.sort()
        paths = ["direct"] if case["state"]["bad"] else ["direct", "commit", "debt"]
        for path in paths:
            with database(default) as db:
                db.deserialize(image)
                db.enable_load_extension(True)
                try:
                    db.load_extension(extension)
                finally:
                    db.enable_load_extension(False)
                events = trace(db, case, model, path)
                traces.append((case["declarations"], path, events))
    assert len(cases) == 6 and len(traces) == 14
    return traces


if __name__ == "__main__":
    default = int(sys.argv[1])
    traces = run(default, sys.argv[2])
    print(f"default={default}: {len(traces)} mixed-timing recovery traces passed, including two dirty origins")
