"""Single-connection sqlite_lean fixtures. See COVERAGE.md for the profile boundaries."""
import argparse
import copy
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
import tempfile

# Python -I omits the script directory. Reuse the shell tests' oracle and schema.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"


@dataclass
class Rows:
    columns: list
    values: list


@dataclass
class Error:
    sqlite: str
    profile_error: str = ""
    prefix: str = "Error"
    memory_difference: str = ""


@dataclass
class Case:
    name: str
    # Each observation is Rows, a change count, Error, or the expected 'ok' detail.
    steps: list
    reopen: tuple
    sample: bool = True


def sample(*rows):
    return Rows(["id", "amount"], list(rows))


SCAN = check.SELECT_ROWS
BIG = 9007199254740993
ITEMS = "SELECT id, r, t, b FROM items ORDER BY id;"
TYPED = Rows(["id", "r", "t", "b"], [
    [1, 1.25, "It's; λ", b"\x00\xff\x80"],
    [2, None, "", b""],
    [3, -2.5, "NULL", None],
])
EDITED = Rows(TYPED.columns, [TYPED.values[0], [2, 1.0, "", b"\xa0"]])
INDEXED = "SELECT id, amount FROM sample INDEXED BY by_amount WHERE amount=7 ORDER BY id;"
FRESH = "SELECT * FROM fresh;"
FRESH_ROWS = Rows(["i", "r", "t", "b", "n"], [[BIG, 0.125, "MiXeD", b"\xff\x00", None]])
MIXED = 'SELECT rowid, "order" FROM "mix;""ed" ORDER BY rowid DESC'
MIXED_ROWS = Rows(["rowid", "order"], [
    [6, "a';--/*b"], [5, None], [4, b"7"], [3, 7.0], [2, 7], [1, "0007"],
])
KEPT = ("SELECT * FROM t ORDER BY i;", Rows(["i", "v"], [[1, "keep"]]))
PACKETS = "SELECT * FROM packets ORDER BY id;"
ORIGINAL = Rows(["id", "data"], [[5, b"\x00\xff"]])
COMMITTED = Rows(ORIGINAL.columns, [*ORIGINAL.values, [6, b""]])

CASES = [
    Case("statement-abort", [
        ("BEGIN;", "transaction"),
        (f"INSERT INTO sample VALUES (1, {BIG});", 1),
        ("UPDATE sample SET amount=NULL WHERE id=404;", 0),
        ("UPDATE sample SET amount=NULL WHERE id=1;",
         Error("NOT NULL constraint failed: sample.amount", "notNull")),
        ("INSERT INTO sample VALUES (1, 0);",
         Error("UNIQUE constraint failed: sample.id", "duplicateRowid")),
        (SCAN, sample([1, BIG])),
        ("INSERT INTO sample VALUES (2, -4);", 1),
        ("COMMIT;", "transaction"),
        ("ROLLBACK;", Error("cannot rollback - no transaction is active", "noTransaction")),
        (SCAN, sample([1, BIG], [2, -4])),
    ], (SCAN, sample([1, BIG], [2, -4]))),

    Case("rollback-and-eof", [
        ("INSERT INTO sample VALUES (9, 7);", 1),
        ("INSERT INTO sample VALUES (4, -3);", 1),
        ("BEGIN;", "transaction"),
        ("UPDATE sample SET amount=-2 WHERE id=9;", 1),
        ("DELETE FROM sample WHERE id=4;", 1),
        ("SELECT * FROM sample WHERE id=9;", sample([9, -2])),
        ("ROLLBACK;", "transaction"),
        ("SELECT amount, id FROM sample ORDER BY id DESC LIMIT 1 OFFSET 1;",
         Rows(["amount", "id"], [[-3, 4]])),
        ("BEGIN;", "transaction"),
        ("DELETE FROM sample WHERE id=9;", 1),
        ("SELECT * FROM sample WHERE id=9;", sample()),
        # EOF with a pending deletion. The committed row must survive reopen.
    ], (SCAN, sample([4, -3], [9, 7]))),

    Case("savepoints", [
        ("SAVEPOINT a;", "transaction"),
        ("INSERT INTO sample VALUES (1, 5);", 1),
        ("SAVEPOINT b;", "transaction"),
        ("UPDATE sample SET amount=6 WHERE id=1;", 1),
        ("ROLLBACK TO b;", "transaction"),
        (SCAN, sample([1, 5])),
        ("DELETE FROM sample WHERE id=1;", 1),
        ("ROLLBACK TO b;", "transaction"),  # b is still live
        ("RELEASE b;", "transaction"),
        ("RELEASE a;", "transaction"),  # outermost release commits
        ("BEGIN;", "transaction"),
        ("DROP TABLE sample;", "schema"),
        ("ROLLBACK;", "transaction"),
        (SCAN, sample([1, 5])),
    ], (SCAN, sample([1, 5]))),

    Case("typed-ddl", [
        ("CREATE TABLE items(id INTEGER PRIMARY KEY, r REAL, t TEXT, b BLOB);", "schema"),
        ("INSERT INTO items VALUES (1, 1.25, 'It''s; λ', X'00FF80');", 1),
        ("INSERT INTO items VALUES (2, NULL, '', X'');", 1),
        ("INSERT INTO items VALUES (3, -2.5, 'NULL', NULL);", 1),
        (ITEMS, TYPED),
        ("UPDATE items SET b=x'a0' WHERE rowid=2;", 1),
        ("UPDATE items SET r=1 WHERE id=2;", 1),
        ("SELECT b,r FROM items WHERE id=2;", Rows(["b", "r"], [[b"\xa0", 1.0]])),
        ("DELETE FROM items WHERE id=3;", 1),
        ("CREATE TABLE fresh(i INTEGER PRIMARY KEY);", "schema"),
        ("INSERT INTO fresh VALUES (2);", 1),
        ("DROP TABLE fresh;", "schema"),
        ("CREATE TABLE fresh(newcol TEXT);", "schema"),
        (FRESH, Rows(["newcol"], [])),
        (ITEMS, EDITED),
    ], (ITEMS, EDITED), sample=False),

    Case("fresh-table", [
        (FRESH, Error("no such table: fresh", prefix="Parse error")),
        ("CREATE TABLE fresh(i INTEGER PRIMARY KEY, r REAL, t TEXT NOT NULL, "
         "b BLOB, n INTEGER) STRICT;", "schema"),
        (f"INSERT INTO fresh VALUES ({BIG}, 0.125, 'MiXeD', X'FF00', NULL);", 1),
        ("UPDATE fresh SET t=NULL WHERE i=7;", 0),
        (f"UPDATE fresh SET t=NULL WHERE i={BIG};", Error("NOT NULL constraint failed: fresh.t")),
        (f"INSERT INTO fresh(t,i) VALUES ('partial',7),('conflict',{BIG});",
         Error("UNIQUE constraint failed: fresh.i")),
        (FRESH, FRESH_ROWS),
    ], (FRESH, FRESH_ROWS), sample=False),

    Case("quoted-any", [
        ('CREATE TABLE "mix;""ed"("order" ANY) STRICT;', "schema"),
        ('INSERT /* ; " */ INTO "mix;""ed"("order") -- ; ignored\n'
         "VALUES ('0007'), (7), (7.0), (X'37'), (NULL), ('a'';--/*b');", 6),
        ("CREATE TABLE other(v TEXT);", "schema"),
        ("INSERT INTO other VALUES ('one'), ('two');", 2),
        ("DELETE FROM other WHERE rowid=1;", 1),
        ("SELECT rowid, v FROM other ORDER BY rowid;", Rows(["rowid", "v"], [[2, "two"]])),
        (MIXED, MIXED_ROWS),  # EOF terminates the SELECT. Rowid 1 survives in this table.
    ], (MIXED, MIXED_ROWS), sample=False),

    Case("constraint-priority", [
        ("CREATE TABLE t(i INTEGER PRIMARY KEY, v TEXT NOT NULL);", "schema"),
        ("INSERT INTO t VALUES (1, 'keep');", 1),
        ("INSERT INTO t VALUES (2, 'undo'), (1, NULL);",
         Error("NOT NULL constraint failed: t.v", memory_difference="UNIQUE constraint failed: t.i")),
        KEPT,
    ], KEPT, sample=False),

    Case("transactional-ddl", [
        ("BEGIN IMMEDIATE;", "transaction"),
        ("CREATE TABLE packets(id INTEGER PRIMARY KEY, data BLOB NOT NULL) STRICT;", "schema"),
        ("INSERT INTO packets VALUES (5, X'00FF');", 1),
        ('SAVEPOINT "swap;1";', "transaction"),
        ("DROP TABLE packets;", "schema"),
        ("CREATE TABLE packets(id INTEGER PRIMARY KEY, note TEXT NOT NULL);", "schema"),
        ("INSERT INTO packets VALUES (5, 'replacement');", 1),
        ("SAVEPOINT child;", "transaction"),
        ("CREATE TABLE scratch(v REAL);", "schema"),
        ("INSERT INTO packets VALUES (6, 'partial'), (7, NULL);",
         Error("NOT NULL constraint failed: packets.note")),
        (PACKETS, Rows(["id", "note"], [[5, "replacement"]])),
        ('ROLLBACK TO SAVEPOINT "SWAP;1";', "transaction"),
        ("RELEASE child;", Error("no such savepoint: child")),
        ("SELECT * FROM scratch;", Error("no such table: scratch", prefix="Parse error")),
        (PACKETS, ORIGINAL),
        ("INSERT INTO packets(data) VALUES (X'');", 1),
        ('RELEASE SAVEPOINT "swap;1";', "transaction"),
        ("END TRANSACTION;", "transaction"),
        ("BEGIN EXCLUSIVE;", "transaction"),
        ("DROP TABLE packets;", "schema"),
        ("ROLLBACK;", "transaction"),
        (PACKETS, COMMITTED),
        ("BEGIN;", "transaction"),
        ("DELETE FROM packets WHERE id=6;", 1),
        (PACKETS, ORIGINAL),  # Pending at EOF. Only SQLite has a file to reopen.
    ], (PACKETS, COMMITTED), sample=False),

    Case("secondary-index", [
        ("CREATE INDEX by_amount ON sample(amount);", "schema"),
        ("INSERT INTO sample VALUES (2, 7);", 1),
        ("INSERT INTO sample VALUES (1, 7);", 1),
        (INDEXED, sample([1, 7], [2, 7])),
        ("UPDATE sample SET amount=8 WHERE id=1;", 1),
        (INDEXED, sample([2, 7])),
        ("DELETE FROM sample WHERE id=2;", 1),
        (INDEXED, sample()),
    ], (INDEXED.replace("amount=7", "amount=8"), sample([1, 8]))),
]


def quote(value):
    """SQLite CLI -quote for the fixture values, including non-UTF-8 blobs."""
    if value is None:
        return "NULL"
    if isinstance(value, bytes):
        return "x'" + value.hex() + "'"
    if isinstance(value, str):
        return "'" + value.replace("'", "''") + "'"
    return str(value)


def sqlite_rows(rows):
    return [",".join(map(quote, row)) + "\n" for row in [rows.columns, *rows.values]]


def oracle_script(native, db, case):
    sql = ["PRAGMA page_size=512;"]
    if case.sample:
        sql.append(check.SCHEMA + ";")
    stdout, stderr = [], []
    for statement, expected in case.steps:
        line = len(sql) + 1
        sql.extend(statement.split("\n"))
        if isinstance(expected, Error):
            stderr.append(f"{expected.prefix} near line {line}: {expected.sqlite}\n")
        elif isinstance(expected, Rows):
            stdout.extend(sqlite_rows(expected))
        elif isinstance(expected, int):
            sql.append("SELECT changes();")
            stdout.extend(sqlite_rows(Rows(["changes()"], [[expected]])))
    result = native("-batch", "-quote", "-header", db, stdin="\n".join(sql) + "\n")
    assert result.returncode == int(bool(stderr)), (case.name, result)
    assert result.stderr == "".join(stderr), (case.name, result.stderr, stderr)
    assert result.stdout == "".join(stdout), (case.name, result.stdout, stdout)


def oracle_reopen(native, db, case):
    sql, rows = case.reopen
    result = native("-readonly", "-quote", "-header", db, "PRAGMA integrity_check; " + sql)
    expected = "'integrity_check'\n'ok'\n" + "".join(sqlite_rows(rows))
    assert check.successful(result) == expected, (case.name, result, expected)


def check_reader(native, db, case):
    # Reuse the packed-image assertions on databases left by the SQL scripts.
    rows = case.reopen[1].values
    before = check.check_image(native, db, rows)
    key = rows[0][0]
    seek = f"SELECT amount FROM sample WHERE id={key} ORDER BY id DESC LIMIT 1"
    assert check.check_select(native, db, seek + ";", ["amount"]) == [[rows[0][1]]]
    assert check.check_select(native, db, seek + " OFFSET 1;", ["amount"]) == []
    assert db.read_bytes() == before, case.name


def session(db, steps, cwd):
    memory = db == ":memory:"
    # The memory shell frames statements on semicolons and EOF, even on one line.
    separator = " " if memory else "\n"
    result = subprocess.run([check.SHELL, "session", db], cwd=cwd,
                            input=separator.join(sql for sql, _ in steps),
                            encoding="utf-8", capture_output=True, timeout=20)
    if memory:
        assert not list(cwd.iterdir()), "memory session left files behind"
    errors = any(isinstance(obs, Error) for _, obs in steps)
    assert result.returncode == int(errors), result
    assert result.stderr == ("sqlite_lean: session completed with errors\n" if errors else ""), result
    lines = result.stdout.splitlines()
    assert len(lines) == len(steps), result
    differences = []
    for line, (sql, obs) in zip(lines, steps):
        event = json.loads(line)
        if isinstance(obs, Rows):
            rows = [[{"blob": v.hex().upper()} if isinstance(v, bytes) else v
                     for v in row] for row in obs.values]
            kind, detail = "rows", {"columns": obs.columns, "rows": rows}
        elif isinstance(obs, Error):
            kind = "error"
            detail = (obs.sqlite if memory else
                      "Silmaril.Formats.Sqlite.WriteProfile.Error." + obs.profile_error)
            if memory and obs.memory_difference and event["detail"] == obs.memory_difference:
                detail = obs.memory_difference
                differences.append(f"{sql} SQLite={obs.sqlite!r} Lean={detail!r}")
        elif isinstance(obs, str):
            kind, detail = "ok", obs
        else:
            kind, detail = "changed", str(obs)
        expected = {"kind": kind, "detail": detail, "sql": sql}
        # Python equality alone would accept True and 1.0 for an integer 1.
        assert json.dumps(event, sort_keys=True) == json.dumps(expected, sort_keys=True), (
            sql, line, expected)
    return differences


def mutated(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1 if value < 2**63 - 1 else value - 1
    if isinstance(value, float):
        return value + 1.0
    if isinstance(value, str):
        return value + "-mutated"
    if isinstance(value, bytes):
        return value + b"\x00"
    if value is None:
        return "mutated-null"
    raise AssertionError(f"no mutation for {value!r}")


def with_first_row_mutated(case):
    changed = copy.deepcopy(case)
    for _, obs in changed.steps:
        if isinstance(obs, Rows) and obs.values and obs.values[0]:
            obs.values[0][0] = mutated(obs.values[0][0])
            return changed
    raise AssertionError(f"no row observation to mutate in {case.name}")


def with_reopen_row_mutated(case):
    changed = copy.deepcopy(case)
    rows = changed.reopen[1]
    if not rows.values or not rows.values[0]:
        raise AssertionError(f"no reopen row to mutate in {case.name}")
    rows.values[0][0] = mutated(rows.values[0][0])
    return changed


def with_first_event_mutated(case):
    changed = copy.deepcopy(case)
    for index, (sql, obs) in enumerate(changed.steps):
        if isinstance(obs, Rows) and obs.values and obs.values[0]:
            obs.values[0][0] = mutated(obs.values[0][0])
            return changed
        if isinstance(obs, Error):
            obs.sqlite = mutated(obs.sqlite)
            obs.profile_error = mutated(obs.profile_error)
            return changed
        if isinstance(obs, str):
            changed.steps[index] = (sql, mutated(obs))
            return changed
        if isinstance(obs, int):
            changed.steps[index] = (sql, mutated(obs))
            return changed
    raise AssertionError(f"no event observation to mutate in {case.name}")


def expect_assertion(label, thunk):
    try:
        thunk()
    except AssertionError:
        print(f"CONTROL {label} failed as expected")
        return
    raise AssertionError(f"mutation control did not fail: {label}")


def run_mutation_controls(native, directory, profile, required):
    oracle_case = with_first_row_mutated(next(case for case in CASES if case.name == "typed-ddl"))
    expect_assertion("oracle row mutation", lambda: oracle_script(
        native, directory / "mutation-oracle.db", oracle_case))

    work = directory / "mutation-lean"
    work.mkdir(exist_ok=True)
    if profile == "reader":
        case = next(case for case in CASES if case.name == "statement-abort")
        db = directory / "mutation-reader.db"
        oracle_script(native, db, case)
        expect_assertion("reader reopen mutation", lambda: check_reader(
            native, db, with_reopen_row_mutated(case)))
        return

    if required:
        case = with_first_event_mutated(next(case for case in CASES if case.name in required))
        db = str(work / f"mutation-{profile}.db") if profile == "file" else ":memory:"
        setup = [(check.SCHEMA + ";", "schema")] if profile != "file" and case.sample else []
        expect_assertion(f"{profile} session event mutation", lambda: session(
            db, setup + case.steps, work))


FILE_CASES = {"statement-abort", "rollback-and-eof"}
MEMORY_CASES = {"typed-ddl", "fresh-table", "quoted-any", "constraint-priority"}
PROFILES = {
    "reader": set(),
    "file": FILE_CASES,
    "memory": MEMORY_CASES,
    "memory-transactions": MEMORY_CASES | {"statement-abort", "savepoints", "transactional-ddl"},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shell", type=Path, default=check.SHELL)
    parser.add_argument("--profile", choices=PROFILES, default="reader")
    parser.add_argument("--allow-known-differences", action="store_true",
                        help="report known diagnostic differences without a failing exit status")
    parser.add_argument("--mutation-control", action="store_true",
                        help="also perturb expected observations and require the runner to fail")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O to enable the assertions")
    required = PROFILES[args.profile]
    assert required <= {case.name for case in CASES}
    check.SHELL = args.shell.resolve(strict=True)
    found_difference = False
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        native = check.oracle(directory)
        version = check.successful(native(":memory:", "SELECT sqlite_version(), sqlite_source_id();"))
        assert version == f"3.54.1|{SOURCE_ID}\n", version
        print(f"Oracle {version.strip()}\nLean {check.SHELL} ({args.profile})")
        work = directory / "lean"
        work.mkdir()
        for case in CASES:
            db = directory / f"oracle-{case.name}.db"
            oracle_script(native, db, case)
            oracle_reopen(native, db, case)
            print(f"ORACLE {case.name} script and reopen")
            if case.name in FILE_CASES:
                check_reader(native, db, case)
                print(f"PASS reader {case.name} committed rows and rowid lookup")
            if case.name not in required:
                print(f"GAP {args.profile} session {case.name}")
            elif args.profile == "file":
                lean_db = work / f"{case.name}.db"
                session(lean_db, case.steps, work)
                before = lean_db.read_bytes()
                oracle_reopen(native, lean_db, case)
                check_reader(native, lean_db, case)
                session(lean_db, [case.reopen], work)
                assert lean_db.read_bytes() == before, case.name
                print(f"PASS file {case.name} script and reopen")
            else:
                oracle_script(native, ":memory:", case)
                # File sessions have an implicit sample table. Memory sessions start empty.
                setup = [(check.SCHEMA + ";", "schema")] if case.sample else []
                differences = session(":memory:", setup + case.steps, work)
                if differences:
                    found_difference = True
                    for message in differences:
                        print(f"DIFF {args.profile} {case.name} {message}")
                else:
                    print(f"PASS {args.profile} {case.name} script")
        if args.mutation_control:
            run_mutation_controls(native, directory, args.profile, required)
    if found_difference and not args.allow_known_differences:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
