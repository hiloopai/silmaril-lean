"""Run through check.py. Each case gets a fresh in-memory database.

SQLite references below use 3.54.1. See inmemorydb.html lines 127–143 and
docs/projects/databases/sqlite-shell.md lines 19–30 for the two sessions.
"""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).parent
SHELL = ".lake/build/bin/sqlite_lean"
WHERE = ["lake", "env", "lean", "-DwarningAsError=true", "--run", HERE / "Where.lean"]

# One statement per line. Pin the schema and data shared with the Lean snapshot.
# stricttables.html lines 161–181, 216–217, lang_expr.html lines 2760–2763,
# lang_insert.html lines 2898–2906 and datatype3.html lines 606–608.
CREATE = ("CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;", "ok", "schema")
FILL = ("INSERT INTO t VALUES(1,7),(2,7),(3,9);", "changed", "3")

# where.sql lines 3–10. Read all rows before filtering so even rows missed by
# every predicate are visible (lang_select.html lines 11115–11119, 11260–11264,
# Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean lines 408–413).
# Compare whole rows as bags (lang_select.html lines 11238–11242, 11276–11286,
# 11427–11430 and 15911–15912). Pair a key hit with a miss as in
# Silmaril/Logic/RelationalQuery/SQLite/Checks.lean lines 53–59 and
# Silmaril/Elf/Sqlelf/SectionsSql/Tests.lean lines 85–96.
FILTERS = [
    ("W00", "id,k", None, None, [[1, 7], [2, 7], [3, 9]]),
    ("W01", "id", "k", 8, []),
    ("W02", "id", "k", 9, [[3]]),
    ("W03", "id", "k", 7, [[1], [2]]),
    ("W04", "k", "k", 7, [[7], [7]]),
    ("W05", "id,k", "k", 7, [[1, 7], [2, 7]]),
    ("W06", "k", "id", 2, [[7]]),
    ("W07", "k", "id", 4, []),
]

# insert-read.sql lines 1–5 and insert-read-error.sql lines 1–7. A duplicate
# key aborts the current statement and preserves the earlier insert
# (lang_createtable.html lines 5947–5952, 6048–6055, lang_conflict.html
# lines 227–235, docs/projects/databases/sqlite-shell.md lines 146–149).
EMPTY = ("SELECT id,k FROM t;", "rows", [])
INSERT = ("INSERT INTO t VALUES(1,7);", "changed", "1")
READ = ("SELECT k FROM t WHERE id=1;", "rows", [[7]])
STATE = ("SELECT id,k FROM t;", "rows", [[1, 7]])
# sqlite3.c lines 97611–97617, 132368–132385 and
# tools/sqlite-lean/SqliteCreate/Session/Database.lean lines 101–103, 192–205.
ERROR = "UNIQUE constraint failed: t.id"
DUPLICATE = ("INSERT INTO t VALUES(1,9);", "error", ERROR)
WRITES = [
    ("I01", "insert-read.sql", [CREATE, EMPTY, INSERT, READ, STATE]),
    ("I02", "insert-read-error.sql", [CREATE, EMPTY, INSERT, STATE, DUPLICATE, STATE, READ]),
]


def check(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label} expected {expected!r}, got {actual!r}")


def fixture(name, steps):
    lines = (HERE / name).read_text().splitlines()
    check(name, lines, [sql for sql, _, _ in steps])
    return [(line, kind, detail) for line, (_, kind, detail) in zip(lines, steps)]


def native_commands(steps):
    # Check each bare SELECT, then pair each value with its storage class.
    # SQLite 3.54.1 lang_corefunc.html lines 268–273 and 723–725.
    for sql, kind, result in steps:
        if kind == "rows":
            yield sql, sorted("|".join(map(str, row)) for row in result)
            projection = sql.split()[1]
            typed = ",".join(f"{c},typeof({c})" for c in projection.split(","))
            yield sql.replace(projection, typed, 1), sorted(
                "|".join(f"{value}|integer" for value in row) for row in result)
        else:
            yield sql, []
            # On the pin I02 returned 1 then 0, observed without EXPLAIN.
            if kind == "changed" or sql == DUPLICATE[0]:
                yield "SELECT changes();", [result if kind == "changed" else "0"]


def native(corpus, case, steps):
    commands = list(native_commands(steps))
    script = "".join(sql + "\n" for sql, _ in commands)
    # Echo separates even empty reads. Continue after the expected collision.
    # cli.html lines 363, 1735–1753, 1759, 1769 and shell.c lines 38402–38407,
    # 38505–38517, 38569–38572, 38599. I02's second INSERT is line 8 with
    # probes. See shell.c lines 1417–1421, 4080–4115, 28675–28681, 38360–38391.
    failure = DUPLICATE in steps
    stderr = f"Error near line 8: {ERROR}\n" if failure else ""
    result = subprocess.run(
        [corpus / "sqlite3", "-batch", *([] if failure else ["-bail"]),
         "-init", "/dev/null", "-list", "-noheader", "-echo", ":memory:"],
        env=os.environ | {"LD_PRELOAD": str(corpus / "libsqlite3.so")},
        input=script, text=True, capture_output=True, timeout=20)
    check(case + " SQLite status", (result.returncode, result.stderr), (int(failure), stderr))
    frames = []
    for line in result.stdout.splitlines():
        if line.startswith(("CREATE ", "INSERT ", "SELECT ")):
            frames.append((line, []))
        elif frames:
            frames[-1][1].append(line)
        else:
            raise SystemExit(f"{case} unexpected SQLite output {line!r}")
    for _, rows in frames:
        rows.sort()
    check(case + " SQLite", frames, commands)
    return frames


def check_rows(label, actual, sql, expected):
    # Require INTEGER cells before comparing values.
    rows = actual["rows"]
    if not isinstance(rows, list) or any(
            not isinstance(row, list) or any(type(cell) is not int for cell in row)
            for row in rows):
        raise SystemExit(f"{label} expected INTEGER cells, got {rows!r}")
    check(label, actual | {"rows": sorted(rows)},
          {"columns": sql.split()[1].split(","), "rows": sorted(expected)})


def check_frame(label, frame, step):
    sql, kind, detail = step
    if kind == "rows":
        check_rows(label, frame["detail"], sql, detail)
        detail = frame["detail"]
    check(label, frame, {"sql": sql, "kind": kind, "detail": detail})


def lean_session(case, steps):
    # docs/projects/databases/sqlite-shell.md lines 129–149,
    # tools/sqlite-lean/SqliteCreate/Session.lean lines 32–44, 80–97 and
    # tools/sqlite-lean/SqliteLean.lean lines 107–116.
    script = "".join(sql + "\n" for sql, _, _ in steps)
    result = subprocess.run([SHELL, "session", ":memory:"], input=script,
                            text=True, capture_output=True, timeout=20)
    failure = any(kind == "error" for _, kind, _ in steps)
    stderr = "sqlite_lean: session completed with errors\n" if failure else ""
    check(case + " Lean status", (result.returncode, result.stderr), (int(failure), stderr))
    frames = [json.loads(line) for line in result.stdout.splitlines()]
    check(case + " Lean statements", len(frames), len(steps))
    for i, (frame, step) in enumerate(zip(frames, steps), 1):
        check_frame(f"{case}.{i} Lean", frame, step)
    return frames


@contextmanager
def reject(report, label, name, reason):
    try:
        yield
    except SystemExit as error:
        if str(error) != f"{label} expected {reason}":
            raise
        report(f"CONTROL {label} rejected {name}", None, None)
    else:
        raise SystemExit(f"{label} accepted {name}")


def lean_filter(case, args):
    result = subprocess.run(WHERE + args, text=True, capture_output=True, timeout=120)
    if result.returncode or result.stderr:
        raise SystemExit(f"{case} Lean exit={result.returncode}\n{result.stdout}{result.stderr}")
    return json.loads(result.stdout)


def run(corpus: Path, mutation_control: bool, report) -> None:
    queries = []
    for _, projection, column, value, rows in FILTERS:
        predicate = "" if column is None else f" WHERE {column}={value}"
        queries.append((f"SELECT {projection} FROM t{predicate};", "rows", rows))
    create, fill, *queries = fixture("where.sql", [CREATE, FILL, *queries])
    full_table = queries[0]
    for (case, projection, column, value, rows), query in zip(FILTERS, queries):
        steps = [create, fill, query]
        frames = native(corpus, case, steps)
        # ClosedSelectWhere.eval returns labelled rows or an explicit failure
        # (Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean lines 401–424).
        args = [projection] if column is None else [projection, column, str(value)]
        actual = lean_filter(case, args)
        check_rows(case + " Lean", actual, query[0], rows)
        report(case, frames, [actual])
        if mutation_control and case == "W00":
            # Exercise the adapter's INTEGER check with a NULL in a projected
            # column. The runtime's diagnostic prefix is an observed spelling.
            bad = subprocess.run(WHERE + ["--null-k"], text=True, capture_output=True, timeout=120)
            check("W00 Lean NULL guard", (bad.returncode, bad.stdout, bad.stderr),
                  (1, "", "uncaught exception: expected an INTEGER in k\n"))
            report("CONTROL W00 Lean rejected a NULL in k", None, None)
            for flag, name, altered in [
                ("--extra-row", "an extra row", [*rows, [5, 11]]),
                ("--missing-row", "a missing row", rows[:-1]),
            ]:
                changed = lean_filter(case, [flag])
                check_rows("W00 altered snapshot", changed, query[0], altered)
                expected = {"columns": ["id", "k"], "rows": rows}
                with reject(report, "W00 Lean", name, f"{expected!r}, got {changed!r}"):
                    check_rows("W00 Lean", changed, query[0], rows)
        if case == "W03":
            # Separate setup. No claim about the chosen plan.
            # lang_createindex.html lines 2582–2585.
            index = ("CREATE INDEX ix ON t(k);", "ok", "schema")
            index_frames = native(corpus, case + "-index", [create, fill, index, query])
            report(case + "-index", index_frames, None)
            # The SQL session restricts WHERE to keys. Check its error and
            # a subsequent read of the full table on this connection.
            # tools/sqlite-lean/SqliteCreate/Session/Database.lean lines 78–94,
            # 208–217 and docs/projects/databases/sqlite-shell.md lines 74–77, 146–149.
            reason = "expected rowid or INTEGER PRIMARY KEY"
            refused = (query[0], "error", reason)
            lean_session(case, [create, fill, refused, full_table])
            report(f"W03 Lean shell rejected WHERE k=7 with {reason}", None, None)
        if mutation_control and case == "W04":
            # Replay the same SQL with only one expected copy of 7.
            wrong = [create, fill, (query[0], "rows", [[7]])]
            with reject(report, "W04 SQLite", "a dropped duplicate",
                        f"{list(native_commands(wrong))!r}, got {frames!r}"):
                native(corpus, case, wrong)

    for case, name, expected in WRITES:
        steps = fixture(name, expected)
        frames = native(corpus, case, steps)
        lean = lean_session(case, steps)
        report(case, frames, [event["detail"] for event in lean if event["kind"] == "rows"])
        if mutation_control and case == "I01":
            # STRICT REAL accepts INTEGER inputs and the shell preserves the .0
            # (tools/sqlite-lean/SqliteCreate/Session/Database.lean lines 145–153,
            # tools/sqlite-lean/SqliteCreate/Session.lean lines 17–23 and
            # Silmaril/Numeric/Ieee754/Decimal.lean lines 119–137).
            real = ("CREATE TABLE t(id INTEGER PRIMARY KEY, k REAL) STRICT;", "ok", "schema")
            with reject(report, "I01.4 Lean", "a REAL cell", "INTEGER cells, got [[7.0]]"):
                lean_session(case, [real, *steps[1:]])
        if mutation_control and case == "I02":
            stale = [*frames[:8], ("SELECT changes();", ["1"]), *frames[9:]]
            with reject(report, "I02 SQLite", "a stale change count (altered copy)",
                        f"{frames!r}, got {stale!r}"):
                check("I02 SQLite", stale, list(native_commands(steps)))
            with reject(report, "I02 SQLite", "a missing final probe (altered copy)",
                        f"{frames!r}, got {frames[:-1]!r}"):
                check("I02 SQLite", frames[:-1], list(native_commands(steps)))
            changed = lean[4] | {"kind": "changed", "detail": "1"}
            with reject(report, "I02.5 Lean", "a missing error (altered copy)",
                        f"{lean[4]!r}, got {changed!r}"):
                check_frame("I02.5 Lean", changed, DUPLICATE)
            # Rerun the whole failed write with the wrong post-error table.
            replaced = lean[5]["detail"] | {"rows": [[1, 9]]}
            wrong = [*steps[:5], (STATE[0], "rows", [[1, 9]]), READ]
            with reject(report, "I02.6 Lean", "a replaced row",
                        f"{replaced!r}, got {lean[5]['detail']!r}"):
                lean_session(case, wrong)
