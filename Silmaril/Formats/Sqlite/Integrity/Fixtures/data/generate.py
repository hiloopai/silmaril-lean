"""Regenerate the stock SQLite fixture databases and record native verdicts.

Only stock SQLite writes these files, through ordinary SQL; nothing here
edits database bytes. Run with `python3 -I generate.py <output-dir>`.
"""
import hashlib
import os
import sqlite3
import sys

SCHEMA = [
    "CREATE TABLE p(id INTEGER PRIMARY KEY,c INTEGER NOT NULL)",
    "CREATE UNIQUE INDEX pc ON p(c)",
    "CREATE TABLE q(id INTEGER PRIMARY KEY,p INTEGER REFERENCES p(id),s INTEGER)",
    "CREATE INDEX qp ON q(p)",
    "CREATE UNIQUE INDEX qs ON q(s)",
]

ROWS = {
    "valid.db": [(1, 1, 5), (2, None, None), (3, 2, None)],
    "foreign-key.db": [(1, 1, 5), (2, 99, None), (3, 2, None)],
}


def build(path, q_rows):
    if os.path.exists(path):
        os.remove(path)
    con = sqlite3.connect(path, isolation_level=None)
    con.execute("PRAGMA page_size=512")
    con.execute("PRAGMA auto_vacuum=NONE")
    con.execute("PRAGMA journal_mode=DELETE")
    con.execute("BEGIN")
    for statement in SCHEMA:
        con.execute(statement)
    con.executemany("INSERT INTO p VALUES(?,?)", [(1, 10), (2, 20)])
    con.executemany("INSERT INTO q VALUES(?,?,?)", q_rows)
    con.execute("COMMIT")
    verdicts = {
        "integrity_check": con.execute("PRAGMA integrity_check").fetchall(),
        "quick_check": con.execute("PRAGMA quick_check").fetchall(),
        "foreign_key_check": con.execute("PRAGMA foreign_key_check").fetchall(),
        "page_count": con.execute("PRAGMA page_count").fetchone()[0],
    }
    con.close()
    return verdicts


def main(out):
    print("sqlite", sqlite3.sqlite_version)
    for name, rows in ROWS.items():
        path = os.path.join(out, name)
        verdicts = build(path, rows)
        digest = hashlib.sha256(open(path, "rb").read()).hexdigest()
        print(name, os.path.getsize(path), digest, verdicts)


if __name__ == "__main__":
    main(sys.argv[1])
