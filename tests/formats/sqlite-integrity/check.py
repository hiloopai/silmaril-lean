#!/usr/bin/env python3
"""Focused sqlite_lean integrity-check regression tests.

Fixtures are synthetic and created under a temporary directory.  The pinned
SQLite amalgamation is compiled into a tiny read-only oracle for differential
checks; sqlite_lean itself must not call it.
"""

from __future__ import annotations

import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SQLITE_LEAN = Path(os.environ.get("SQLITE_LEAN", ROOT / ".lake/build/bin/sqlite_lean"))
UPSTREAM = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100"
SQLITE3_C = UPSTREAM / "sqlite3.c"
SQLITE3_H = UPSTREAM / "sqlite3.h"

ORACLE_C = r'''
#include "sqlite3.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void print_value(const char *name, const char *text){
  printf("%s\t", name);
  if( text==0 ) text = "<null>";
  for(const char *p=text; *p; p++) putchar((*p=='\n' || *p=='\r') ? '|' : *p);
  putchar('\n');
}

static void print_error(const char *name, const char *text){
  char buffer[1024];
  snprintf(buffer, sizeof(buffer), "ERROR:%s", text ? text : "unknown");
  print_value(name, buffer);
}

static void run(sqlite3 *db, const char *name, const char *pragma){
  sqlite3_stmt *stmt = 0;
  int rc = sqlite3_prepare_v2(db, pragma, -1, &stmt, 0);
  if( rc!=SQLITE_OK ){
    print_error(name, sqlite3_errmsg(db));
    return;
  }
  while( (rc = sqlite3_step(stmt))==SQLITE_ROW ){
    const unsigned char *text = sqlite3_column_text(stmt, 0);
    print_value(name, text ? (const char*)text : "<null>");
  }
  if( rc!=SQLITE_DONE ) print_error(name, sqlite3_errmsg(db));
  sqlite3_finalize(stmt);
}

int main(int argc, char **argv){
  if( argc!=2 ) return 64;
  if( sqlite3_libversion_number()!=3054001 ){
    fprintf(stderr, "unexpected sqlite version %d\n", sqlite3_libversion_number());
    return 65;
  }
  sqlite3 *db = 0;
  int rc = sqlite3_open_v2(argv[1], &db, SQLITE_OPEN_READONLY, 0);
  if( rc!=SQLITE_OK ){
    printf("full\tERROR:%s\n", db ? sqlite3_errmsg(db) : "open failed");
    printf("quick\tERROR:%s\n", db ? sqlite3_errmsg(db) : "open failed");
    if( db ) sqlite3_close(db);
    return 0;
  }
  run(db, "full", "PRAGMA integrity_check");
  run(db, "quick", "PRAGMA quick_check");
  sqlite3_close(db);
  return 0;
}
'''


def compile_oracle(tmp: Path) -> Path:
    source = tmp / "oracle.c"
    exe = tmp / "oracle"
    source.write_text(ORACLE_C)
    cc = os.environ.get("CC", "cc")
    subprocess.run(
        [cc, "-O1", f"-I{UPSTREAM}", str(source), str(SQLITE3_C), "-lpthread", "-ldl", "-lm", "-o", str(exe)],
        check=True,
        cwd=ROOT,
    )
    return exe


def oracle(exe: Path, db: Path) -> dict[str, list[str]]:
    proc = subprocess.run([str(exe), str(db)], check=True, text=True, capture_output=True)
    out: dict[str, list[str]] = {"full": [], "quick": []}
    for line in proc.stdout.splitlines():
        name, value = line.split("\t", 1)
        out[name].append(value)
    return out


def make_db(path: Path, ddl: str, rows: list[tuple[int, int | None]]) -> None:
    con = sqlite3.connect(path)
    try:
        con.execute("PRAGMA page_size=512")
        con.executescript(ddl)
        con.executemany("INSERT INTO t(id,c) VALUES (?,?)", rows)
        con.commit()
    finally:
        con.close()


def rewrite_schema(path: Path, name: str, sql: str) -> None:
    con = sqlite3.connect(path)
    try:
        con.execute("PRAGMA writable_schema=ON")
        con.execute("UPDATE sqlite_schema SET sql=? WHERE name=?", (sql, name))
        con.commit()
    finally:
        con.close()


def run_lean(db: Path, quick: bool = False) -> tuple[int, dict]:
    args = [str(SQLITE_LEAN), "integrity-check"]
    if quick:
        args.append("--quick")
    args.append(str(db))
    proc = subprocess.run(args, text=True, capture_output=True)
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise AssertionError(f"sqlite_lean emitted non-JSON stdout for {db}: {proc.stdout!r}\nstderr={proc.stderr}") from exc
    return proc.returncode, payload


def assert_lean(db: Path, quick: bool, code: int, status: str, **fields: str) -> dict:
    got_code, payload = run_lean(db, quick)
    assert got_code == code, (db, quick, got_code, payload)
    assert payload["status"] == status, (db, quick, payload)
    assert payload["scope"]["runtimeFallback"] is False
    for key, value in fields.items():
        assert payload.get(key) == value, (db, quick, key, payload)
    return payload


def assert_oracle_ok(rows: list[str]) -> None:
    assert rows == ["ok"], rows


def main() -> int:
    if not SQLITE_LEAN.exists():
        raise SystemExit(f"missing sqlite_lean at {SQLITE_LEAN}; run `lake build sqlite_lean` first")
    if not SQLITE3_C.exists() or not SQLITE3_H.exists():
        raise SystemExit("missing pinned SQLite amalgamation")

    with tempfile.TemporaryDirectory(prefix="silmaril-sqlite-integrity-") as td:
        tmp = Path(td)
        oracle_exe = compile_oracle(tmp)

        clean = tmp / "clean.db"
        make_db(clean, "CREATE TABLE t(id INTEGER PRIMARY KEY, c INTEGER NOT NULL)", [(1, 10), (2, 20)])
        assert_lean(clean, False, 0, "clean", result="ok")
        assert_lean(clean, True, 0, "clean", result="ok")
        o = oracle(oracle_exe, clean)
        assert_oracle_ok(o["full"])
        assert_oracle_ok(o["quick"])

        indexed = tmp / "indexed.db"
        make_db(
            indexed,
            "CREATE TABLE t(id INTEGER PRIMARY KEY, c INTEGER NOT NULL); CREATE INDEX tc ON t(c)",
            [(1, 10), (2, 20)],
        )
        assert_lean(indexed, False, 0, "clean", result="ok")
        assert_lean(indexed, True, 0, "clean", result="ok")
        o = oracle(oracle_exe, indexed)
        assert_oracle_ok(o["full"])
        assert_oracle_ok(o["quick"])

        full_only = tmp / "full-only.db"
        make_db(
            full_only,
            "CREATE TABLE t(id INTEGER PRIMARY KEY, c INTEGER NOT NULL); CREATE UNIQUE INDEX tc ON t(c)",
            [(1, 10), (2, 20)],
        )
        rewrite_schema(full_only, "tc", "CREATE UNIQUE INDEX tc ON t(id)")
        assert_lean(full_only, False, 1, "invalid", result="corrupt", failure="index-membership:tc")
        assert_lean(full_only, True, 0, "clean", result="ok")
        o = oracle(oracle_exe, full_only)
        assert o["quick"] == ["ok"], o
        assert any("missing from index tc" in row for row in o["full"]), o

        not_null = tmp / "not-null.db"
        make_db(not_null, "CREATE TABLE t(id INTEGER PRIMARY KEY, c)", [(1, None), (2, 20)])
        rewrite_schema(not_null, "t", "CREATE TABLE t(id INTEGER PRIMARY KEY, c INTEGER NOT NULL)")
        assert_lean(not_null, False, 1, "invalid", result="corrupt", failure="not-null")
        assert_lean(not_null, True, 1, "invalid", result="corrupt", failure="not-null")
        o = oracle(oracle_exe, not_null)
        assert any("NULL value in t.c" in row for row in o["full"]), o
        assert any("NULL value in t.c" in row for row in o["quick"]), o

        malformed = tmp / "malformed.db"
        shutil.copyfile(clean, malformed)
        with malformed.open("r+b") as f:
            f.seek(512)
            f.write(b"\x00")
        assert_lean(malformed, False, 1, "invalid", result="corrupt", failure="page-2")
        assert_lean(malformed, True, 1, "invalid", result="corrupt", failure="page-2")
        o = oracle(oracle_exe, malformed)
        assert any(row.startswith("ERROR:") or "malformed" in row or "database disk image" in row for row in o["full"]), o

        unsupported = tmp / "unsupported-interior.db"
        make_db(
            unsupported,
            "CREATE TABLE t(id INTEGER PRIMARY KEY, c INTEGER NOT NULL)",
            [(i, i) for i in range(1, 300)],
        )
        assert_lean(unsupported, False, 3, "unsupported", result="inconclusive", gap="interior-page")
        assert_lean(unsupported, True, 3, "unsupported", result="inconclusive", gap="interior-page")
        o = oracle(oracle_exe, unsupported)
        assert_oracle_ok(o["full"])
        assert_oracle_ok(o["quick"])

        sidecar = tmp / "with-sidecar.db"
        shutil.copyfile(clean, sidecar)
        (tmp / "with-sidecar.db-wal").write_bytes(b"synthetic sidecar")
        proc = subprocess.run([str(SQLITE_LEAN), "integrity-check", str(sidecar)], text=True, capture_output=True)
        assert proc.returncode == 1, proc
        assert "sidecar" in proc.stderr.lower(), proc.stderr

    print("sqlite_lean integrity-check synthetic differential tests passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
