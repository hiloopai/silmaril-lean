#!/usr/bin/env python3
"""
Boundary tests for SQLite limits against a local SQLite library.

Validates that the limits modeled in Silmaril/Semantics/SQLite/Limits/Defs.lean
match the behavior of the local SQLite build, using sqlite3.Connection.setlimit()
to set small temporary limits and exercise them.

Tested categories:
  - SQLITE_LIMIT_COLUMN (projection width, insert value count)
  - SQLITE_LIMIT_EXPR_DEPTH (nested expression depth)
  - SQLITE_LIMIT_COMPOUND_SELECT (UNION terms)
  - SQLITE_LIMIT_FUNCTION_ARG (function argument arity via printf)
  - SQLITE_LIMIT_VARIABLE_NUMBER (host parameter index)
  - Hard BMS cap (64 source tables in a join — not adjustable)

Each test sets a limit to a small value N, verifies that a query at
exactly N succeeds, and that a query at N+1 fails with an appropriate
error. This confirms the limits are inclusive upper bounds as modeled.

Usage:
    python3 -I tests/sqlite-limits/boundary.py

Reference: SQLite 3.46.1  https://www.sqlite.org/limits.html
"""
import sqlite3
import sys
import unittest

# sqlite3_limit() category constants (from sqlite3.h)
SQLITE_LIMIT_LENGTH = 0
SQLITE_LIMIT_SQL_LENGTH = 1
SQLITE_LIMIT_COLUMN = 2
SQLITE_LIMIT_EXPR_DEPTH = 3
SQLITE_LIMIT_COMPOUND_SELECT = 4
SQLITE_LIMIT_VDBE_OP = 5
SQLITE_LIMIT_FUNCTION_ARG = 6
SQLITE_LIMIT_ATTACHED = 7
SQLITE_LIMIT_LIKE_PATTERN_LENGTH = 8
SQLITE_LIMIT_VARIABLE_NUMBER = 9
SQLITE_LIMIT_TRIGGER_DEPTH = 10
SQLITE_LIMIT_WORKER_THREADS = 11


def get_sqlite_version():
    """Return the SQLite library version string."""
    conn = sqlite3.connect(":memory:")
    ver = conn.execute("SELECT sqlite_version()").fetchone()[0]
    conn.close()
    return ver


def setlimit(conn, category, value):
    """Set a sqlite3_limit and return the previous value."""
    return conn.setlimit(category, value)


class TestDefaults(unittest.TestCase):
    """Verify that queried defaults match Defs.lean's LimitProfile.default.

    Some defaults depend on compile-time settings (SQLITE_MAX_*) and may
    differ from the standard sqliteLimit.h values. The test distinguishes:
    - 'standard': must match (compile-time override is unusual)
    - 'build_varies': reported but not a hard failure
    """

    # Expected defaults from SQLite 3.46.1 src/sqliteLimit.h
    # (category, expected_value, may_vary_by_build)
    EXPECTED = [
        (SQLITE_LIMIT_LENGTH, 1_000_000_000, False),
        (SQLITE_LIMIT_SQL_LENGTH, 1_000_000_000, False),
        (SQLITE_LIMIT_COLUMN, 2000, False),
        (SQLITE_LIMIT_EXPR_DEPTH, 1000, True),
        (SQLITE_LIMIT_COMPOUND_SELECT, 500, False),
        (SQLITE_LIMIT_VDBE_OP, 250_000_000, False),
        (SQLITE_LIMIT_FUNCTION_ARG, 127, True),
        (SQLITE_LIMIT_ATTACHED, 10, False),
        (SQLITE_LIMIT_LIKE_PATTERN_LENGTH, 50_000, False),
        (SQLITE_LIMIT_VARIABLE_NUMBER, 32766, True),
        (SQLITE_LIMIT_TRIGGER_DEPTH, 1000, False),
        (SQLITE_LIMIT_WORKER_THREADS, 0, False),
    ]

    NAMES = {
        SQLITE_LIMIT_LENGTH: "SQLITE_LIMIT_LENGTH",
        SQLITE_LIMIT_SQL_LENGTH: "SQLITE_LIMIT_SQL_LENGTH",
        SQLITE_LIMIT_COLUMN: "SQLITE_LIMIT_COLUMN",
        SQLITE_LIMIT_EXPR_DEPTH: "SQLITE_LIMIT_EXPR_DEPTH",
        SQLITE_LIMIT_COMPOUND_SELECT: "SQLITE_LIMIT_COMPOUND_SELECT",
        SQLITE_LIMIT_VDBE_OP: "SQLITE_LIMIT_VDBE_OP",
        SQLITE_LIMIT_FUNCTION_ARG: "SQLITE_LIMIT_FUNCTION_ARG",
        SQLITE_LIMIT_ATTACHED: "SQLITE_LIMIT_ATTACHED",
        SQLITE_LIMIT_LIKE_PATTERN_LENGTH: "SQLITE_LIMIT_LIKE_PATTERN_LENGTH",
        SQLITE_LIMIT_VARIABLE_NUMBER: "SQLITE_LIMIT_VARIABLE_NUMBER",
        SQLITE_LIMIT_TRIGGER_DEPTH: "SQLITE_LIMIT_TRIGGER_DEPTH",
        SQLITE_LIMIT_WORKER_THREADS: "SQLITE_LIMIT_WORKER_THREADS",
    }

    def test_standard_defaults(self):
        """Limits that should not vary by build match the Lean model."""
        conn = sqlite3.connect(":memory:")
        for cat, expected, varies in self.EXPECTED:
            if varies:
                continue
            actual = setlimit(conn, cat, -1)
            self.assertEqual(
                actual,
                expected,
                f"{self.NAMES[cat]} ({cat}): expected {expected}, got {actual}",
            )
        conn.close()

    def test_build_varying_defaults(self):
        """Limits that may vary by build are reported."""
        conn = sqlite3.connect(":memory:")
        for cat, standard, varies in self.EXPECTED:
            if not varies:
                continue
            actual = setlimit(conn, cat, -1)
            if actual != standard:
                print(
                    f"  NOTE: {self.NAMES[cat]} ({cat}): "
                    f"standard={standard}, this build={actual}"
                )
            # Always passes — informational only
        conn.close()


class TestColumnLimit(unittest.TestCase):
    """SQLITE_LIMIT_COLUMN: projection width and insert value count."""

    LIMIT = 10  # small test limit

    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        setlimit(self.conn, SQLITE_LIMIT_COLUMN, self.LIMIT)

    def tearDown(self):
        self.conn.close()

    def test_select_at_limit(self):
        """SELECT with exactly LIMIT columns succeeds."""
        cols = ", ".join(str(i) for i in range(self.LIMIT))
        self.conn.execute(f"SELECT {cols}")

    def test_select_over_limit(self):
        """SELECT with LIMIT+1 columns fails."""
        cols = ", ".join(str(i) for i in range(self.LIMIT + 1))
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(f"SELECT {cols}")
        self.assertIn("column", str(ctx.exception).lower())

    def test_insert_at_limit(self):
        """INSERT with exactly LIMIT values succeeds."""
        col_defs = ", ".join(f"c{i} INT" for i in range(self.LIMIT))
        self.conn.execute(f"CREATE TABLE t({col_defs})")
        vals = ", ".join("0" for _ in range(self.LIMIT))
        self.conn.execute(f"INSERT INTO t VALUES({vals})")

    def test_create_table_over_limit(self):
        """CREATE TABLE with LIMIT+1 columns fails.
        The column limit is enforced at table creation time."""
        col_defs = ", ".join(f"c{i} INT" for i in range(self.LIMIT + 1))
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(f"CREATE TABLE t2({col_defs})")
        self.assertIn("column", str(ctx.exception).lower())


class TestExprDepth(unittest.TestCase):
    """SQLITE_LIMIT_EXPR_DEPTH: nested expression tree depth.

    Caveat: SQLite counts expression depth after parenthesis removal
    and expression rewrites during name resolution (src/resolve.c).
    The raw syntactic nesting depth of `(((1+1)+1)+1)` does not map
    1:1 to SQLite's internal expression depth because each `+` node
    adds a binary operator with two children. We test a generous limit
    and verify that:
      1. A known-shallow expression succeeds at the limit.
      2. An expression well above the limit fails.
    """

    LIMIT = 50

    def setUp(self):
        self.conn = sqlite3.connect(":memory:", cached_statements=0)
        self.compile_max = setlimit(self.conn, SQLITE_LIMIT_EXPR_DEPTH, self.LIMIT)

    def test_request(self):
        # Initialize the connection before lowering the bound. Re-prepare
        # the same statement each time so cached bytecode cannot mask a change.
        self.assertEqual(self.conn.execute("SELECT 1").fetchone(), (1,))
        category = SQLITE_LIMIT_EXPR_DEPTH
        prior = min(self.compile_max, self.LIMIT)
        self.assertEqual(setlimit(self.conn, category, -1), prior)
        self.assertEqual(setlimit(self.conn, category, 0), prior)
        self.assertEqual(self.conn.getlimit(category), 0)
        if self.compile_max:
            with self.assertRaisesRegex(sqlite3.OperationalError, "depth"):
                self.conn.execute("SELECT 1")
        else:
            self.assertEqual(self.conn.execute("SELECT 1").fetchone(), (1,))
        self.assertEqual(setlimit(self.conn, category, 2**31 - 1), 0)
        self.assertEqual(self.conn.getlimit(category), self.compile_max)
        self.assertEqual(self.conn.execute("SELECT 1").fetchone(), (1,))

    def tearDown(self):
        self.conn.close()

    def _nested_expr(self, depth):
        """Build a nested expression: (((... 1 + 1) + 1) + 1)."""
        expr = "1"
        for _ in range(depth):
            expr = f"({expr} + 1)"
        return expr

    def test_shallow_at_limit(self):
        """A shallow expression at the limit succeeds.
        With limit 50, nesting 10 levels is well within bounds."""
        expr = self._nested_expr(min(10, max(0, self.compile_max - 1)))
        self.conn.execute(f"SELECT {expr}")

    def test_over_limit(self):
        """Expression well above LIMIT fails."""
        if not self.compile_max:
            self.skipTest("expression depth checking is compiled out")
        # Use a generous margin to ensure we exceed the post-resolution depth
        expr = self._nested_expr(self.LIMIT * 3)
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(f"SELECT {expr}")
        self.assertIn("expression", str(ctx.exception).lower())


class TestCompoundSelect(unittest.TestCase):
    """SQLITE_LIMIT_COMPOUND_SELECT: UNION terms."""

    LIMIT = 5

    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        setlimit(self.conn, SQLITE_LIMIT_COMPOUND_SELECT, self.LIMIT)

    def tearDown(self):
        self.conn.close()

    def test_at_limit(self):
        """Compound SELECT with exactly LIMIT terms succeeds."""
        terms = " UNION ALL ".join(f"SELECT {i}" for i in range(self.LIMIT))
        self.conn.execute(terms)

    def test_over_limit(self):
        """Compound SELECT with LIMIT+1 terms fails."""
        terms = " UNION ALL ".join(f"SELECT {i}" for i in range(self.LIMIT + 1))
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(terms)
        err = str(ctx.exception).lower()
        self.assertTrue(
            "compound" in err or "too many" in err,
            f"Expected compound-related error, got: {ctx.exception}",
        )


class TestFunctionArg(unittest.TestCase):
    """SQLITE_LIMIT_FUNCTION_ARG: function argument arity."""

    LIMIT = 8

    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        setlimit(self.conn, SQLITE_LIMIT_FUNCTION_ARG, self.LIMIT)

    def tearDown(self):
        self.conn.close()

    def test_at_limit(self):
        """printf with exactly LIMIT arguments succeeds."""
        fmt = "%d" * (self.LIMIT - 1)  # -1 because format string is arg 1
        args = ", ".join("1" for _ in range(self.LIMIT - 1))
        self.conn.execute(f"SELECT printf('{fmt}', {args})")

    def test_over_limit(self):
        """printf with LIMIT+1 arguments fails."""
        fmt = "%d" * self.LIMIT  # format string + LIMIT value args = LIMIT+1
        args = ", ".join("1" for _ in range(self.LIMIT))
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(f"SELECT printf('{fmt}', {args})")
        err = str(ctx.exception).lower()
        self.assertTrue(
            "argument" in err or "too many" in err,
            f"Expected argument-related error, got: {ctx.exception}",
        )


class TestVariableNumber(unittest.TestCase):
    """SQLITE_LIMIT_VARIABLE_NUMBER: host parameter index."""

    LIMIT = 10

    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        setlimit(self.conn, SQLITE_LIMIT_VARIABLE_NUMBER, self.LIMIT)

    def tearDown(self):
        self.conn.close()

    def test_at_limit(self):
        """Parameter ?N at exactly LIMIT succeeds."""
        self.conn.execute(
            f"SELECT ?{self.LIMIT}",
            tuple(0 for _ in range(self.LIMIT)),
        )

    def test_over_limit(self):
        """Parameter ?N at LIMIT+1 fails."""
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(
                f"SELECT ?{self.LIMIT + 1}",
                tuple(0 for _ in range(self.LIMIT + 1)),
            )
        err = str(ctx.exception).lower()
        self.assertTrue(
            "variable" in err or "parameter" in err or "too many" in err,
            f"Expected variable-related error, got: {ctx.exception}",
        )


class TestJoinTableCap(unittest.TestCase):
    """Hard BMS cap: 64 source tables in a join.

    This is a compile-time constant (BMS = sizeof(Bitmask)*8 = 64),
    not adjustable via sqlite3_limit(). We test that a join with 64
    tables succeeds and 65 fails.

    Note: this test creates 65 tables and may be slow on some systems.
    """

    BMS = 64

    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        for i in range(self.BMS + 1):
            self.conn.execute(f"CREATE TABLE t{i}(x)")

    def tearDown(self):
        self.conn.close()

    def test_at_bms(self):
        """Join with exactly BMS (64) tables succeeds."""
        tables = ", ".join(f"t{i}" for i in range(self.BMS))
        self.conn.execute(f"SELECT * FROM {tables}")

    def test_over_bms(self):
        """Join with BMS+1 (65) tables fails."""
        tables = ", ".join(f"t{i}" for i in range(self.BMS + 1))
        with self.assertRaises(sqlite3.OperationalError) as ctx:
            self.conn.execute(f"SELECT * FROM {tables}")
        err = str(ctx.exception).lower()
        self.assertTrue(
            "join" in err or "table" in err or "too many" in err,
            f"Expected join-related error, got: {ctx.exception}",
        )


if __name__ == "__main__":
    ver = get_sqlite_version()
    print(f"SQLite version: {ver}")
    print(f"Python sqlite3 module version: {sqlite3.sqlite_version}")
    print(f"Python version: {sys.version}")
    print()
    unittest.main(verbosity=2)
