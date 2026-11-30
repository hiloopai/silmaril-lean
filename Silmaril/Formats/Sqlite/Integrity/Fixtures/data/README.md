# Stock-SQLite fixture files

`valid.db`, `foreign-key.db`, `text.db`, `raw-text.db` and
`integer-text.db` were written by stock SQLite through ordinary SQL only; no
database bytes were edited. The last three hold one table `t` with an
INTEGER-affinity column `n` and an untyped column `x`. They hold benign text
data: `raw-text.db` stores the byte `0xff` as TEXT through
`CAST(x'ff' AS TEXT)`, which stock SQLite accepts under UTF-8 without
validating it. The generator lives here as a
Markdown code block rather than a `.py` file so that `make scope` does not
treat it as a build input. Its native results and hashes are in the topic
README (`../../README.md`, "Fixtures").

To regenerate, save the block as `generate.py` outside the repository and run
`python3 -I generate.py <output-dir>`. Then compare the printed hashes with
the README.

```python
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


TEXT_SCHEMA = "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)"

TEXT_ROWS = {
    "text.db": ["(1,5,'abc')", "(2,-3,NULL)"],
    "raw-text.db": ["(1,5,CAST(x'ff' AS TEXT))"],
    "integer-text.db": ["(1,'abc','x')"],
}


def build(path, fill):
    if os.path.exists(path):
        os.remove(path)
    con = sqlite3.connect(path, isolation_level=None)
    con.execute("PRAGMA page_size=512")
    con.execute("PRAGMA auto_vacuum=NONE")
    con.execute("PRAGMA journal_mode=DELETE")
    con.execute("BEGIN")
    fill(con)
    con.execute("COMMIT")
    verdicts = {
        "integrity_check": con.execute("PRAGMA integrity_check").fetchall(),
        "quick_check": con.execute("PRAGMA quick_check").fetchall(),
        "foreign_key_check": con.execute("PRAGMA foreign_key_check").fetchall(),
        "page_count": con.execute("PRAGMA page_count").fetchone()[0],
    }
    con.close()
    return verdicts


def fill_pq(q_rows):
    def fill(con):
        for statement in SCHEMA:
            con.execute(statement)
        con.executemany("INSERT INTO p VALUES(?,?)", [(1, 10), (2, 20)])
        con.executemany("INSERT INTO q VALUES(?,?,?)", q_rows)
    return fill


def fill_t(rows):
    def fill(con):
        con.execute(TEXT_SCHEMA)
        for row in rows:
            con.execute("INSERT INTO t VALUES" + row)
    return fill


def main(out):
    print("sqlite", sqlite3.sqlite_version)
    files = [(name, fill_pq(rows)) for name, rows in ROWS.items()]
    files += [(name, fill_t(rows)) for name, rows in TEXT_ROWS.items()]
    for name, fill in files:
        path = os.path.join(out, name)
        verdicts = build(path, fill)
        digest = hashlib.sha256(open(path, "rb").read()).hexdigest()
        print(name, os.path.getsize(path), digest, verdicts)


if __name__ == "__main__":
    main(sys.argv[1])
```
