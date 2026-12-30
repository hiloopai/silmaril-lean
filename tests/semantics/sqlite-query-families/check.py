"""Compare pinned SQLite with Lean, or check SQLite examples from the repository root.

    lake build --wfail +Silmaril.Semantics.SQLite.Relational.Addition.Examples
    python3 -I tests/semantics/sqlite-query-families/check.py
    lake build --wfail +Silmaril.Semantics.SQLite.Relational.Substitution.Defs sqlite_lean
    python3 -I tests/semantics/sqlite-query-families/check.py --tables
    python3 -I tests/semantics/sqlite-query-families/check.py --examples

Each blank-line-separated SQL block gets a fresh connection. The addition
transcript records case ID, displayed cell, typeof and the A10 equality probe
(addition.sql lines 37–40, SQLite 3.54.1 lang_corefunc.html lines 723–725).
Review SQL and Lean tree shapes by hand. See lines 149–174 for A10 overflow.
"""
import argparse
from contextlib import contextmanager
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import secrets
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORPUS = ROOT / "corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped"
EXAMPLES = ROOT / "Silmaril/Semantics/SQLite/Relational/Addition/Examples.lean"
SQL = HERE / "addition.sql"
EXPECTED = HERE / "addition.expected"
LEAN = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin", "--json"]
NAMESPACE = "Silmaril.SQLite.Relational.Addition.Examples"
SHARED = [f"A{i:02}" for i in range(1, 11)]
CASES = SHARED + ["S01", "S02", "S03", "S04"]

# CORPUS/SHA256SUMS lines 1–2 and CORPUS/receipt.json lines 29–50.
PINS = {
    "libsqlite3.so": "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8",
    "sqlite3": "26c71865aa7f7ce686f47e8b3c306b98b3d7fb3b181a759f388bb01284c1b870",
}
# SQLite 3.54.1 sqlite3.c lines 470–472.
SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
# Observed output of PRAGMA compile_options, including one newline per row
# (SQLite 3.54.1 pragma.html lines 736–741).
OPTIONS_SHA256 = "264a27df57bd9ec614a77cd66793522a35eb887d37cd44be1510ed1dd1899266"


def sqlite(sql):
    result = subprocess.run(
        [CORPUS / "sqlite3", "-batch", "-bail", "-init", "/dev/null", "-list",
         "-noheader", ":memory:", sql],
        env=os.environ | {"LD_PRELOAD": str(CORPUS / "libsqlite3.so")},
        text=True, capture_output=True, timeout=20)
    if result.returncode or result.stderr:
        raise SystemExit(f"SQLite exited {result.returncode} for {sql}\n{result.stderr}")
    return result.stdout


def check_corpus():
    sums = "".join(f"{digest}  {name}\n" for name, digest in PINS.items())
    if (CORPUS / "SHA256SUMS").read_text() != sums:
        raise SystemExit("SQLite SHA256SUMS changed")
    receipt = json.loads((CORPUS / "receipt.json").read_text())
    if {out["object"]: out["sha256"] for out in receipt["outputs"]} != PINS:
        raise SystemExit("SQLite receipt hashes changed")
    for name, digest in PINS.items():
        if sha256((CORPUS / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")

    version, _, options = sqlite("SELECT sqlite_version(), sqlite_source_id(); "
                                 "PRAGMA compile_options;").partition("\n")
    if version != f"3.54.1|{SOURCE_ID}" or sha256(options.encode()).hexdigest() != OPTIONS_SHA256:
        raise SystemExit(f"Unexpected SQLite identity or compile options\n{version}\n{options}")
    for expr, expected in [("1+1", "2|integer"),
                           ("9223372036854775807+1", "9.2233720368547758e+18|real")]:
        actual = sqlite(f"SELECT {expr}, typeof({expr});")
        if actual != expected + "\n":
            raise SystemExit(f"Smoke check {expr} returned {actual!r}, expected {expected}")
    print(f"SQLite {version} ({len(options.splitlines())} compile options verified)")


def check_whitespace(path, source):
    for number, line in enumerate(source.splitlines(), 1):
        if line.rstrip() != line:
            raise SystemExit(f"{path}:{number}: trailing whitespace")
    if not source.endswith("\n") or source.endswith("\n\n"):
        raise SystemExit(f"{path}: expected one final newline")


def run_cases():
    blocks = SQL.read_text().strip().split("\n\n")
    if len(blocks) != len(CASES):
        raise SystemExit(f"Expected {len(CASES)} SQL blocks, got {len(blocks)}")
    transcript, shared, raw = [], {}, []
    for case, block in zip(CASES, blocks):
        label, *queries = block.splitlines()
        match = re.fullmatch(r"SELECT ([^;]+);", queries[0]) if queries else None
        if label != f"-- {case}" or not match:
            raise SystemExit(f"Expected -- {case} and a bare SELECT, got\n{block}")
        expr = match[1]
        probes = [f"SELECT typeof({expr});"]
        if case == "A10":
            probes.append(f"SELECT ({expr})=9223372036854775808.0;")
        if queries[1:] != probes:
            raise SystemExit(f"{case} expected probes {probes}, got {queries[1:]}")
        output = sqlite("\n".join(queries))
        raw.extend(output.splitlines(keepends=True))
        cells = output.splitlines()
        if len(cells) != len(queries) or any(not cell or "|" in cell for cell in cells):
            raise SystemExit(f"{case} expected one cell per query, got {cells!r}")
        transcript.append("|".join([case, *cells]) + "\n")
        if case in SHARED:
            shared[case] = (queries[0], cells)
    return transcript, shared, raw


def check_transcript(expected, actual):
    if expected != actual:
        raise SystemExit("".join(unified_diff(expected, actual, "addition.expected", "SQLite")))


class LeanFailure(SystemExit):
    def __init__(self, errors):
        self.errors = errors
        super().__init__("\n".join(f"{label}: {message}" for label, message in errors))


def lean(source, checks=None):
    labels = {}
    if checks:
        # One command per line gives each diagnostic a case ID. Require the last
        # command to execute even if Lean reports errors in earlier commands.
        marker = "addition-" + secrets.token_hex(16)
        source += f"\nnamespace {NAMESPACE}\n"
        labels = dict(enumerate(checks, source.count("\n") + 1))
        source += "\n".join(checks.values()) + f'\nend {NAMESPACE}\n#eval IO.println "{marker}"\n'
    result = subprocess.run(LEAN, cwd=ROOT, input=source, text=True, capture_output=True)
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    errors = [(labels.get(m["pos"]["line"], m["pos"]["line"]), m["data"])
              for m in messages if m["severity"] == "error"]
    if result.stderr or result.returncode != int(bool(errors)):
        raise SystemExit(f"Unexpected Lean exit {result.returncode}\n{result.stdout}{result.stderr}")
    if checks and [m["data"] for m in messages if m["severity"] == "information"] != [marker + "\n"]:
        raise SystemExit(f"Missing or unexpected Lean completion output\n{result.stdout}")
    if errors:
        raise LeanFailure(errors)


def check_lean(source, shared):
    headers = re.findall(r"^-- ([AS]\d\d) \| (SELECT [^;]+;) \|", source, re.M)
    queries = [(case, sql) for case, (sql, _) in shared.items()]
    if headers != queries:
        raise SystemExit(f"Lean cases differ from SQL\nLean {headers}\nSQL {queries}")

    # Reuse each proof with the actual SQLite cell as its required result
    # (Examples.lean lines 25–28 and 63–67, addition.expected line 10).
    checks = {}
    for case, (_, cells) in shared.items():
        if case == "A10":
            if cells != ["9.2233720368547758e+18", "real", "1"]:
                raise SystemExit(f"A10 expected SQLite REAL 2^63, got {cells}")
            value = "Int64.minValue"
        else:
            value, kind = cells
            if kind != "integer" or not re.fullmatch(r"[0-9]+", value) or int(value) >= 2**63:
                raise SystemExit(f"{case} expected an in-range INTEGER, got {cells}")
        name = case.lower()
        checks[case] = (f"example : Substitution.ClosedExpr.eval (fun _ => none) {name}.tree "
                        f"= .ok (.integer {value}) := {name}.checked")
    checks["Number.lhs"] = "example : overflow.lhs = .integer Int64.maxValue := rfl"
    checks["Number.rhs"] = "example : overflow.rhs = .integer 1 := rfl"
    checks["Number.result"] = ("example : Number.add? overflow.lhs overflow.rhs = "
                               "some (.real ⟨0x43e0000000000000, by decide +kernel⟩) := overflow.checked")
    lean(source, checks)


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise SystemExit(f"Cannot uniquely locate mutation target {old!r}")
    return source.replace(old, new)


def comparison_control(source, shared, labels, reason):
    lean(source)  # The changed source must compile by itself.
    try:
        check_lean(source, shared)
    except LeanFailure as error:
        if ({key for key, _ in error.errors} != set(labels) or
                any(not message.startswith(reason) for _, message in error.errors)):
            raise
        print(f"CONTROL Lean source compiled, comparison caught {reason} at {', '.join(labels)}")
        return
    raise SystemExit(f"Expected Lean comparison to reject {labels}")


@contextmanager
def expect_failure(label, *diagnostics):
    try:
        yield
    except SystemExit as error:
        if any(text not in str(error) for text in diagnostics):
            raise
        print(f"CONTROL {label}")
    else:
        raise SystemExit(f"Mutation did not fail: {label}")


def controls(expected, actual, raw, source, shared):
    with expect_failure("SQLite transcript diff caught the wrong INTEGER 3 for A01",
                        "-A01|3|integer\n+A01|2|integer\n"):
        check_transcript(["A01|3|integer\n", *expected[1:]], actual)

    if len(raw) != 29 or len(expected) != 14:
        raise SystemExit("Expected 29 raw SQLite lines and 14 labelled rows")
    with expect_failure("transcript diff rejected 29 raw SQLite lines for 14 labelled rows",
                        "-A01|2|integer\n", "+2\n+integer\n"):
        check_transcript(expected, raw)

    with expect_failure("addition.sql:1: trailing whitespace (in-memory copy)",
                        f"{SQL}:1: trailing whitespace"):
        check_whitespace(SQL, SQL.read_text().replace("\n", " \n", 1))

    old = "add (lit 1) (lit 1), .integer 2, rfl"
    changed = replace_once(source, old, "add (lit 1) (lit 1), .integer 3, rfl")
    line = source[:source.index(old)].count("\n") + 1
    try:
        lean(changed)
    except LeanFailure as error:
        if ([key for key, _ in error.errors] != [line] or
                "type mismatch" not in str(error).lower() or "rfl" not in str(error)):
            raise
    else:
        raise SystemExit(f"Expected a type mismatch at A01, line {line}")
    print(f"CONTROL Lean rejected A01 with expected INTEGER 3 on line {line}")

    changed = replace_once(source, "add (lit 40) (lit 2), .integer 42",
                           "add (lit 40) (lit 3), .integer 43")
    comparison_control(changed, shared, ["A06"], "Type mismatch")

    hidden = replace_once(source, ".integer Int64.minValue", ".integer 12345")
    hidden = replace_once(hidden, "-- A02 |", "/-\n-- A02 |")
    hidden = replace_once(hidden, "private structure NumberCase", "-/\nprivate structure NumberCase")
    comparison_control(hidden, shared, SHARED[1:], "Unknown identifier")

    changed = replace_once(source, ".integer Int64.maxValue, .integer 1,", ".integer 1, .integer 1,")
    changed = replace_once(changed, "some (.real ⟨0x43e0000000000000, by decide +kernel⟩)",
                           "some (.integer 2)")
    comparison_control(changed, shared, ["Number.lhs", "Number.result"], "Type mismatch")


def main():
    args = parse_args()
    if args.examples:
        import runpy

        for name in ("check.py", "examples.py", "families.sql", "plans.sql",
                     "families.expected", "plans.expected"):
            path = HERE / name
            check_whitespace(path, path.read_text())
        check_corpus()
        suite = runpy.run_path(str(HERE / "examples.py"))
        suite["run"](CORPUS, args.mutation_control)
        return
    if args.tables:
        check_tables(args.mutation_control)
        return

    # Check the three addition inputs and this runner (addition.sql lines 1–56,
    # addition.expected lines 1–14 and Addition/Examples.lean lines 21–74).
    files = (Path(__file__), SQL, EXPECTED, EXAMPLES)
    for path in files:
        check_whitespace(path, path.read_text())
    print("Whitespace passed for " + ", ".join(path.name for path in files))
    check_corpus()
    actual, shared, raw = run_cases()
    expected = EXPECTED.read_text().splitlines(keepends=True)
    check_transcript(expected, actual)
    print(f"SQLite matched {len(actual)} expected rows")
    if args.sqlite_only:
        return

    source = EXAMPLES.read_text()
    check_lean(source, shared)
    print("A01–A09 matched Lean INTEGERs. A10 known difference and Number.add? REAL bits verified.")
    if args.mutation_control:
        controls(expected, actual, raw, source, shared)


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--sqlite-only", action="store_true", help="run only the SQLite addition checks")
    modes.add_argument("--tables", action="store_true", help="compare filters and insert/read sessions")
    modes.add_argument("--examples", action="store_true", help="check families.sql and plans.sql on SQLite")
    parser.add_argument("--mutation-control", action="store_true",
                        help="also require the checks to reject deliberate errors")
    args = parser.parse_args()
    if args.sqlite_only and args.mutation_control:
        parser.error("--mutation-control is unavailable with --sqlite-only")
    return args


def compare_reads(case, frames, lean):
    # Compare the actual typeof probes with Lean's checked INTEGER cells.
    # Keep statement order and row multiplicity (lang_select.html lines
    # 11427–11430 and 15911–15912, lang_corefunc.html lines 723–725, SQLite 3.54.1).
    native = [sorted(rows) for sql, rows in frames if "typeof(" in sql]
    if lean is not None:
        observed = [sorted("|".join(f"{n}|integer" for n in row) for row in event["rows"])
                    for event in lean]
        if native != observed:
            raise SystemExit(f"{case} SQLite {native!r} differs from Lean {observed!r}")
    return native


def check_tables(mutation_control):
    import runpy

    for name in ("check.py", "tables.py", "Where.lean", "where.sql",
                 "insert-read.sql", "insert-read-error.sql"):
        path = HERE / name
        check_whitespace(path, path.read_text())
    check_corpus()
    suite = runpy.run_path(str(HERE / "tables.py"))
    read_counts = {f"W{i:02}": 1 for i in range(8)}
    read_counts.update({"W03-index": 1, "I01": 3, "I02": 4})
    rejections = ["W03 Lean shell rejected WHERE k=7 with expected rowid or INTEGER PRIMARY KEY"]
    if mutation_control:
        rejections.extend([
            "CONTROL W00 Lean rejected a NULL in k",
            "CONTROL W00 Lean rejected an extra row",
            "CONTROL W00 Lean rejected a missing row",
            "CONTROL W04 SQLite rejected a dropped duplicate",
            "CONTROL I01.4 Lean rejected a REAL cell",
            "CONTROL I02 SQLite rejected a stale change count (altered copy)",
            "CONTROL I02 SQLite rejected a missing final probe (altered copy)",
            "CONTROL I02.5 Lean rejected a missing error (altered copy)",
            "CONTROL I02.6 Lean rejected a replaced row",
        ])
    seen = []

    def report(label, frames, lean):
        if frames is None:
            if label not in rejections or lean is not None:
                raise SystemExit(f"{label} missing SQLite results")
            print(label)
        else:
            if label not in read_counts or (lean is None) != (label == "W03-index"):
                raise SystemExit(f"{label} unexpected choice of engines")
            reads = compare_reads(label, frames, lean)
            count = read_counts[label]
            if len(reads) != count:
                raise SystemExit(f"{label} expected {count} reads, got {reads!r}")
            if label == "I02":
                changes = [(i, rows) for i, (sql, rows) in enumerate(frames, 1)
                           if sql == "SELECT changes();"]
                if changes != [(5, ["1"]), (9, ["0"])]:
                    raise SystemExit(f"I02 expected changes() of 1 then 0, got {changes!r}")
                print("I02 SQLite changes() observed 1 then 0 without EXPLAIN")
            engines = "SQLite only" if lean is None else "SQLite and Lean"
            print(f"{label} {engines} {reads}")
        seen.append(label)

    suite["run"](CORPUS, mutation_control, report)
    wanted = list(read_counts) + rejections
    if sorted(seen) != sorted(wanted):
        raise SystemExit(f"Incomplete table comparison: expected {wanted}, got {seen}")
    print("Table controls complete" if mutation_control else "Table comparisons complete")


if __name__ == "__main__":
    main()
