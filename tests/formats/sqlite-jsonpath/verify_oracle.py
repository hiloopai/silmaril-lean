#!/usr/bin/env python3
"""Verify tests/formats/sqlite-jsonpath/fixtures.json against pinned SQLite 3.54.1.

Builds the vendored amalgamation at corpus/sqlite/upstream/sqlite-amalgamation-3540100
if --sqlite-bin is not supplied, checks sqlite_version() and sqlite_source_id(),
and verifies every fixture case's recoverable expected outcome.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
FIXTURES = pathlib.Path(__file__).resolve().parent / "fixtures.json"
NULL_SENTINEL = "__SQLITE_NULL_SENTINEL__"


def sql_quote(s: str) -> str:
    return "'" + s.replace("'", "''") + "'"


def sql_val(v) -> str:
    if v is None:
        return "NULL"
    if isinstance(v, bool):
        return "json('true')" if v else "json('false')"
    if isinstance(v, (int, float)):
        return str(v)
    if isinstance(v, str):
        return sql_quote(v)
    raise TypeError(f"Unsupported edit value: {v!r}")


def build_pinned_sqlite(amalg_dir: pathlib.Path, out_bin: pathlib.Path) -> None:
    sqlite3_c = amalg_dir / "sqlite3.c"
    shell_c = amalg_dir / "shell.c"
    if not sqlite3_c.exists() or not shell_c.exists():
        raise FileNotFoundError(f"Missing vendored amalgamation in {amalg_dir}")
    subprocess.run(
        [
            "gcc", "-O2", "-DSQLITE_THREADSAFE=1",
            str(sqlite3_c), str(shell_c),
            "-lm", "-lpthread", "-ldl",
            "-o", str(out_bin),
        ],
        check=True,
    )


def run_sql(sqlite_bin: pathlib.Path, sql: str) -> tuple[int, str, str]:
    proc = subprocess.run(
        [str(sqlite_bin), ":memory:", "-cmd", f".nullvalue {NULL_SENTINEL}", sql],
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout.strip(), proc.stderr.strip()


def build_query(case: dict) -> str:
    op = case["op"]
    args = [sql_quote(case["doc"])]
    if "paths" in case:
        args.extend(sql_quote(p) for p in case["paths"])
    elif "edits" in case:
        for p, v in case["edits"]:
            args.append(sql_quote(p))
            args.append(sql_val(v))
    return f"SELECT {op}({', '.join(args)});"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sqlite-bin", type=pathlib.Path, default=None)
    args = ap.parse_args()

    data = json.loads(FIXTURES.read_text(encoding="utf-8"))
    pin = data["oracle"]

    amalg_dir = ROOT / pin["amalgamation_dir"]
    sqlite3_c = amalg_dir / "sqlite3.c"
    if sqlite3_c.exists():
        digest = hashlib.sha256(sqlite3_c.read_bytes()).hexdigest()
        if digest != pin["sqlite3_c_sha256"]:
            print(f"ERROR: sqlite3.c sha256 mismatch: {digest} != {pin['sqlite3_c_sha256']}", file=sys.stderr)
            return 1

    with tempfile.TemporaryDirectory(prefix="sqlite-jsonpath-oracle-") as td:
        if args.sqlite_bin is not None:
            sqlite_bin = args.sqlite_bin
        else:
            sqlite_bin = pathlib.Path(td) / "sqlite3"
            build_pinned_sqlite(amalg_dir, sqlite_bin)

        rc, out, err = run_sql(sqlite_bin, "SELECT sqlite_version() || '|' || sqlite_source_id();")
        if rc != 0:
            print(f"ERROR: failed to query version: {err}", file=sys.stderr)
            return 1
        expected_id = f"{pin['version']}|{pin['source_id']}"
        if out != expected_id:
            print(f"ERROR: oracle version mismatch: got {out!r}, expected {expected_id!r}", file=sys.stderr)
            return 1

        failures = []
        for case in data["cases"]:
            sql = build_query(case)
            rc, out, err = run_sql(sqlite_bin, sql)
            exp = case["expected"]
            if exp["status"] == "ok":
                actual = None if out == NULL_SENTINEL else out
                if rc != 0 or actual != exp["value"]:
                    failures.append((case["id"], f"expected ok {exp['value']!r}, got rc={rc} out={actual!r} err={err!r}"))
            else:
                needle = exp["error_contains"]
                if rc == 0 or needle not in err:
                    failures.append((case["id"], f"expected error containing {needle!r}, got rc={rc} out={out!r} err={err!r}"))

        if failures:
            for cid, msg in failures:
                print(f"FAIL {cid}: {msg}", file=sys.stderr)
            print(f"{len(failures)}/{len(data['cases'])} fixtures failed", file=sys.stderr)
            return 1

        print(f"OK: {len(data['cases'])}/{len(data['cases'])} fixtures matched pinned SQLite {pin['version']}")
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
