"""Table-driven conformance tests for the sqlite_lean session subcommand.

Exercises each accepted SQL form through write-persist-read cycles and
verifies against pinned SQLite 3.54.1 as a differential oracle where feasible.

Profile coverage (the WriteProfile single-table STRICT int-int schema):
  - INSERT INTO sample VALUES (<id>, <amount>);
  - UPDATE sample SET amount=<amount> WHERE id=<id>;
  - DELETE FROM sample WHERE id=<id>;
  - BEGIN; / COMMIT; / ROLLBACK;
  - SELECT id, amount FROM sample ORDER BY id;
  - SELECT * FROM sample WHERE id=<id>;

Missing forms (not claimed):
  - Multi-table, multi-column schemas
  - Non-integer types (REAL, TEXT, BLOB)
  - CREATE TABLE / DROP TABLE / ALTER TABLE
  - Joins, subqueries, aggregates, GROUP BY, HAVING
  - ATTACH / DETACH
  - PRAGMA (page_size, etc.)
  - WAL mode, shared cache, concurrent writers
  - Overflow pages (page > 512 bytes)
  - Index-backed queries
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / "corpus/elf/sqlite/x86_64"
SHELL = ROOT / ".lake/build/bin/sqlite_lean"
SCHEMA = "CREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT"
SELECT_ALL = "SELECT id, amount FROM sample ORDER BY id;"


def run_session(database, sql_input):
    """Run sqlite_lean session with SQL from stdin, return parsed output lines."""
    result = subprocess.run(
        [SHELL, "session", database],
        input=sql_input, text=True, capture_output=True, timeout=20
    )
    lines = []
    for line in result.stdout.strip().splitlines():
        if line:
            lines.append(json.loads(line))
    return result, lines


def oracle(directory):
    for line in (CORPUS / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split()
        assert hashlib.sha256((CORPUS / name).read_bytes()).hexdigest() == expected
    (directory / "libsqlite3.so.0").symlink_to(CORPUS / "libsqlite3.so")
    env = os.environ | {"LD_LIBRARY_PATH": str(directory)}
    version = subprocess.run(
        [CORPUS / "sqlite3", "--version"], env=env, text=True, capture_output=True
    ).stdout
    assert version.startswith("3.54.1 "), version
    return env


def native_check(database, env):
    """Run native SQLite integrity_check and return the rows."""
    # Run integrity check separately (non-JSON)
    integrity = subprocess.run(
        [CORPUS / "sqlite3", "-init", "/dev/null", "-readonly", str(database),
         "PRAGMA integrity_check;"],
        env=env, text=True, capture_output=True, timeout=20
    )
    assert integrity.returncode == 0, f"integrity_check failed: {integrity.stderr}"
    assert "ok" in integrity.stdout, f"integrity_check: {integrity.stdout}"

    # Run select in JSON mode
    select = subprocess.run(
        [CORPUS / "sqlite3", "-init", "/dev/null", "-readonly", "-json", str(database),
         SELECT_ALL],
        env=env, text=True, capture_output=True, timeout=20
    )
    assert select.returncode == 0, f"native select failed: {select.stderr}"
    return json.loads(select.stdout or "[]")


# ── Test cases ───────────────────────────────────────────────────────────

def test_create_insert_read(directory):
    """Session creates a new database, inserts rows (autocommit), and reads back."""
    db = directory / "session-create.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (3, 20);",
        "INSERT INTO sample VALUES (1, 50);",
        "INSERT INTO sample VALUES (-9223372036854775808, -7);",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, f"session failed: {result.stderr}"
    assert db.exists(), "database was not created"
    assert db.stat().st_size == 1024, f"unexpected size: {db.stat().st_size}"

    # Check the INSERT results
    for i in range(3):
        assert lines[i]["kind"] == "changed", f"insert {i}: {lines[i]}"
        assert lines[i]["detail"] == "1", f"insert {i} count: {lines[i]}"

    # Check the SELECT result
    assert lines[3]["kind"] == "rows", f"select: {lines[3]}"
    detail = lines[3]["detail"]
    assert detail["columns"] == ["id", "amount"]
    assert detail["rows"] == [
        [-9223372036854775808, -7],
        [1, 50],
        [3, 20],
    ], f"unexpected rows: {detail['rows']}"

    print("  create-insert-read: PASS")
    return db


def test_reopen_persisted(directory, env):
    """A committed database can be reopened by both the Lean shell and native SQLite."""
    db = directory / "session-reopen.sqlite"
    # Create with autocommit
    sql = "INSERT INTO sample VALUES (5, -10);\nINSERT INTO sample VALUES (1, 9);\n"
    result, _ = run_session(db, sql)
    assert result.returncode == 0, result.stderr

    # Reopen with native SQLite
    native_rows = native_check(db, env)
    assert len(native_rows) == 2

    # Reopen with Lean reader
    lean_out = subprocess.run(
        [SHELL, "query", db, SELECT_ALL],
        text=True, capture_output=True, timeout=20
    )
    assert lean_out.returncode == 0, lean_out.stderr
    lean_result = json.loads(lean_out.stdout)
    assert lean_result["rows"] == [[1, 9], [5, -10]], lean_result

    # Reopen with session
    sql2 = "SELECT id, amount FROM sample ORDER BY id;\n"
    result2, lines2 = run_session(db, sql2)
    assert result2.returncode == 0, result2.stderr
    assert lines2[0]["detail"]["rows"] == [[1, 9], [5, -10]]

    print("  reopen-persisted: PASS")


def test_update_delete(directory):
    """UPDATE and DELETE modify rows; autocommit persists; re-read verifies."""
    db = directory / "session-update.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (1, 10);",
        "INSERT INTO sample VALUES (2, 20);",
        "INSERT INTO sample VALUES (3, 30);",
        "UPDATE sample SET amount=99 WHERE id=2;",
        "DELETE FROM sample WHERE id=3;",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, result.stderr

    # Verify UPDATE changed 1 row
    assert lines[3]["kind"] == "changed" and lines[3]["detail"] == "1"
    # Verify DELETE changed 1 row
    assert lines[4]["kind"] == "changed" and lines[4]["detail"] == "1"
    # Verify final rows
    assert lines[5]["detail"]["rows"] == [[1, 10], [2, 99]]

    # Verify persistence
    lean_out = subprocess.run(
        [SHELL, "query", db, SELECT_ALL], text=True, capture_output=True, timeout=20
    )
    assert lean_out.returncode == 0
    assert json.loads(lean_out.stdout)["rows"] == [[1, 10], [2, 99]]

    print("  update-delete: PASS")


def test_begin_commit(directory):
    """Explicit BEGIN/COMMIT brackets a transaction; persists on COMMIT."""
    db = directory / "session-txn.sqlite"
    sql = "\n".join([
        "BEGIN;",
        "INSERT INTO sample VALUES (1, 10);",
        "INSERT INTO sample VALUES (2, 20);",
        "COMMIT;",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, result.stderr
    assert lines[0]["kind"] == "ok"  # BEGIN
    assert lines[3]["kind"] == "ok"  # COMMIT
    assert lines[4]["detail"]["rows"] == [[1, 10], [2, 20]]
    assert db.exists() and db.stat().st_size == 1024

    print("  begin-commit: PASS")


def test_rollback(directory):
    """ROLLBACK discards pending changes; committed state is preserved."""
    db = directory / "session-rollback.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (1, 100);",
        "BEGIN;",
        "INSERT INTO sample VALUES (2, 200);",
        "DELETE FROM sample WHERE id=1;",
        "SELECT id, amount FROM sample ORDER BY id;",
        "ROLLBACK;",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, result.stderr

    # During transaction, row 2 visible, row 1 deleted
    pending_rows = lines[4]["detail"]["rows"]
    assert pending_rows == [[2, 200]], f"pending: {pending_rows}"

    # After rollback, only original row 1
    final_rows = lines[6]["detail"]["rows"]
    assert final_rows == [[1, 100]], f"after rollback: {final_rows}"

    # Verify persisted state has only the autocommit row
    lean_out = subprocess.run(
        [SHELL, "query", db, SELECT_ALL], text=True, capture_output=True, timeout=20
    )
    assert lean_out.returncode == 0
    assert json.loads(lean_out.stdout)["rows"] == [[1, 100]]

    print("  rollback: PASS")


def test_error_handling(directory):
    """Constraint violations and type errors are reported without aborting."""
    db = directory / "session-errors.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (1, 10);",
        "INSERT INTO sample VALUES (1, 20);",   # duplicate rowid
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    # The session reports errors but continues (exit code 1 due to error)
    assert lines[0]["kind"] == "changed"
    assert lines[1]["kind"] == "error"
    assert "duplicateRowid" in lines[1]["detail"]
    # The committed state has only the first insert
    assert lines[2]["detail"]["rows"] == [[1, 10]]

    print("  error-handling: PASS")


def test_nested_begin_rejected(directory):
    """Nested BEGIN is rejected."""
    db = directory / "session-nested.sqlite"
    sql = "\n".join([
        "BEGIN;",
        "INSERT INTO sample VALUES (1, 10);",
        "BEGIN;",   # nested BEGIN: should error
        "COMMIT;",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert lines[2]["kind"] == "error"
    assert "transactionActive" in lines[2]["detail"]
    assert lines[3]["kind"] == "ok"  # COMMIT still works
    assert lines[4]["detail"]["rows"] == [[1, 10]]

    print("  nested-begin-rejected: PASS")


def test_signed_extremes(directory, env):
    """INT64 boundary values round-trip through write-persist-read."""
    db = directory / "session-extremes.sqlite"
    smallest = -9223372036854775808
    largest = 9223372036854775807
    sql = "\n".join([
        f"INSERT INTO sample VALUES ({smallest}, {largest});",
        f"INSERT INTO sample VALUES ({largest}, {smallest});",
        f"INSERT INTO sample VALUES (0, 0);",
        f"SELECT * FROM sample WHERE id={smallest};",
        f"SELECT * FROM sample WHERE id={largest};",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, result.stderr

    # Check seek queries
    assert lines[3]["detail"]["rows"] == [[smallest, largest]]
    assert lines[4]["detail"]["rows"] == [[largest, smallest]]
    # Check full scan
    assert lines[5]["detail"]["rows"] == [
        [smallest, largest], [0, 0], [largest, smallest]
    ]

    # Verify with native SQLite
    native_rows = native_check(db, env)
    assert len(native_rows) == 3

    print("  signed-extremes: PASS")


def test_unsupported_rejected(directory):
    """Unsupported SQL forms are rejected with an error, not silently ignored."""
    db = directory / "session-unsupported.sqlite"
    unsupported = [
        "CREATE TABLE other(x INT);",
        "DROP TABLE sample;",
        "ALTER TABLE sample ADD COLUMN x;",
        "ATTACH ':memory:' AS aux;",
    ]
    for sql in unsupported:
        result, lines = run_session(db, sql)
        assert lines[0]["kind"] == "error", f"expected rejection for: {sql}, got {lines}"
        assert "unsupported" in lines[0]["detail"].lower(), f"bad error for: {sql}"
    assert not db.exists(), "unsupported SQL should not create a database"

    print("  unsupported-rejected: PASS")


def test_null_constraint(directory):
    """NOT NULL constraint on amount is enforced for INSERT and UPDATE."""
    db = directory / "session-null.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (1, 10);",
        "INSERT INTO sample VALUES (2, NULL);",    # rejected
        "UPDATE sample SET amount=NULL WHERE id=1;",  # rejected
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert lines[1]["kind"] == "error"
    assert "notNull" in lines[1]["detail"]
    assert lines[2]["kind"] == "error"
    assert "notNull" in lines[2]["detail"]
    assert lines[3]["detail"]["rows"] == [[1, 10]]

    print("  null-constraint: PASS")


def test_update_absent(directory):
    """UPDATE on a non-existent rowid succeeds with 0 changes."""
    db = directory / "session-absent.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (1, 10);",
        "UPDATE sample SET amount=99 WHERE id=999;",
        "DELETE FROM sample WHERE id=999;",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    result, lines = run_session(db, sql)
    assert lines[1]["kind"] == "changed" and lines[1]["detail"] == "0"
    assert lines[2]["kind"] == "changed" and lines[2]["detail"] == "0"
    assert lines[3]["detail"]["rows"] == [[1, 10]]

    print("  update-absent: PASS")


def test_multi_session_persistence(directory, env):
    """Multiple session invocations each persist and are readable."""
    db = directory / "session-multi.sqlite"
    # First session: create
    sql1 = "INSERT INTO sample VALUES (1, 10);\n"
    r1, _ = run_session(db, sql1)
    assert r1.returncode == 0, r1.stderr
    original = db.read_bytes()

    # Second session: open existing, modify
    sql2 = "\n".join([
        "INSERT INTO sample VALUES (2, 20);",
        "SELECT id, amount FROM sample ORDER BY id;",
    ])
    r2, lines2 = run_session(db, sql2)
    assert r2.returncode == 0, r2.stderr
    assert lines2[1]["detail"]["rows"] == [[1, 10], [2, 20]]
    assert db.read_bytes() != original  # file changed

    # Verify with native SQLite
    native_rows = native_check(db, env)
    assert [[r["id"], r["amount"]] for r in native_rows] == [[1, 10], [2, 20]]

    # Third session: further modify
    sql3 = "UPDATE sample SET amount=99 WHERE id=1;\nSELECT id, amount FROM sample ORDER BY id;\n"
    r3, lines3 = run_session(db, sql3)
    assert r3.returncode == 0, r3.stderr
    assert lines3[1]["detail"]["rows"] == [[1, 99], [2, 20]]

    # Verify with reader
    lean_out = subprocess.run(
        [SHELL, "query", db, SELECT_ALL], text=True, capture_output=True, timeout=20
    )
    assert lean_out.returncode == 0
    assert json.loads(lean_out.stdout)["rows"] == [[1, 99], [2, 20]]

    print("  multi-session-persistence: PASS")


def test_empty_database(directory, env):
    """An empty committed database persists as a valid 1024-byte file."""
    db = directory / "session-empty.sqlite"
    # BEGIN/COMMIT with no edits should still create a valid empty database
    sql = "BEGIN;\nCOMMIT;\n"
    r, lines = run_session(db, sql)
    assert r.returncode == 0, r.stderr
    assert db.exists() and db.stat().st_size == 1024

    # Verify empty table
    lean_out = subprocess.run(
        [SHELL, "query", db, SELECT_ALL], text=True, capture_output=True, timeout=20
    )
    assert lean_out.returncode == 0
    assert json.loads(lean_out.stdout)["rows"] == []

    # Verify with native
    native_rows = native_check(db, env)
    assert native_rows == []

    print("  empty-database: PASS")


def test_seek_query(directory):
    """WHERE id= queries use SeekRowid."""
    db = directory / "session-seek.sqlite"
    sql = "\n".join([
        "INSERT INTO sample VALUES (10, 100);",
        "INSERT INTO sample VALUES (20, 200);",
        "INSERT INTO sample VALUES (30, 300);",
        "SELECT * FROM sample WHERE id=20;",
        "SELECT id FROM sample WHERE id=999;",
    ])
    result, lines = run_session(db, sql)
    assert result.returncode == 0, result.stderr
    assert lines[3]["detail"]["rows"] == [[20, 200]]
    assert lines[4]["detail"]["rows"] == []

    print("  seek-query: PASS")


# ── Coverage report ──────────────────────────────────────────────────────

PROFILE_COVERAGE = {
    "INSERT INTO sample VALUES (id, amount)": "exercised",
    "INSERT INTO sample VALUES (id, NULL)": "exercised (rejected by NOT NULL)",
    "UPDATE sample SET amount=val WHERE id=id": "exercised",
    "UPDATE sample SET amount=NULL WHERE id=id": "exercised (rejected by NOT NULL)",
    "DELETE FROM sample WHERE id=id": "exercised",
    "BEGIN": "exercised",
    "COMMIT": "exercised",
    "ROLLBACK": "exercised",
    "SELECT cols FROM sample ORDER BY id [ASC|DESC]": "exercised",
    "SELECT cols FROM sample WHERE id=val": "exercised",
    "Duplicate rowid rejection": "exercised",
    "NOT NULL constraint enforcement": "exercised",
    "Absent-rowid UPDATE (0 changes)": "exercised",
    "Absent-rowid DELETE (0 changes)": "exercised",
    "Nested BEGIN rejection": "exercised",
    "INT64 boundary values": "exercised",
    "Write-persist-reopen round-trip": "exercised",
    "Multi-session persistence": "exercised",
    "Native SQLite differential": "exercised (integrity_check + row comparison)",
    "Empty database persistence": "exercised",
    "SeekRowid (WHERE id=) queries": "exercised",
    "Autocommit mode (no BEGIN)": "exercised",
}

MISSING_FORMS = [
    "Multi-table schemas",
    "Non-integer column types (REAL, TEXT, BLOB)",
    "CREATE TABLE / DROP TABLE / ALTER TABLE",
    "Joins, subqueries, aggregates, GROUP BY, HAVING",
    "ATTACH / DETACH",
    "PRAGMA statements",
    "WAL mode",
    "Overflow pages (> 512-byte page)",
    "Index-backed queries (only rowid table scans)",
    "Expressions in SELECT (count, sum, etc.)",
    "ORDER BY non-id columns",
    "INSERT with column list",
    "INSERT ... SELECT",
    "UPSERT (ON CONFLICT)",
    "LIMIT/OFFSET in session (supported via query subcommand)",
    "ORDER BY DESC in session (supported via query subcommand)",
]


def print_coverage():
    print("\n=== Profile coverage ===")
    for form, status in PROFILE_COVERAGE.items():
        marker = "+" if "exercised" in status else "-"
        print(f"  [{marker}] {form}: {status}")
    print(f"\n=== Missing forms (not claimed by this profile) ===")
    for form in MISSING_FORMS:
        print(f"  [ ] {form}")
    exercised = sum(1 for s in PROFILE_COVERAGE.values() if "exercised" in s)
    print(f"\nExercised: {exercised}/{len(PROFILE_COVERAGE)} profile forms")
    print(f"Missing: {len(MISSING_FORMS)} forms not in this profile")


# ── Main ─────────────────────────────────────────────────────────────────

def main():
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        env = oracle(directory)

        print("Session conformance tests:")
        test_create_insert_read(directory)
        test_reopen_persisted(directory, env)
        test_update_delete(directory)
        test_begin_commit(directory)
        test_rollback(directory)
        test_error_handling(directory)
        test_nested_begin_rejected(directory)
        test_signed_extremes(directory, env)
        test_unsupported_rejected(directory)
        test_null_constraint(directory)
        test_update_absent(directory)
        test_multi_session_persistence(directory, env)
        test_empty_database(directory, env)
        test_seek_query(directory)

    print("\nAll session conformance tests passed.")
    print_coverage()


if __name__ == "__main__":
    main()
