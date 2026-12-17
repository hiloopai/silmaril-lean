#!/usr/bin/env python3
"""Carry a region-partition manifest as SQLite and back.

SQLite is a transport. Its rows carry no proof authority: a database read back
here becomes the same JSON manifest, which `validate.py` and the Lean checks
then judge. The schema is the two row tables, `tokens` and `cst_nodes`, plus a
`views` table for the overlapping secondary intervals and a `manifest`
key/value table for the input identity and producer record. Metadata columns
hold JSON objects of at most 1024 bytes, which SQLite does not interpret
beyond `json_valid`.

Usage:
  transport_sqlite.py to-sqlite MANIFEST.json OUT.db
  transport_sqlite.py to-json DB > MANIFEST.json
  transport_sqlite.py roundtrip MANIFEST.json   (exit 1 unless JSON -> SQLite -> JSON is identical)
"""

import json
import os
import sqlite3
import sys
import tempfile

SCHEMA_SQL = """
CREATE TABLE manifest (key TEXT PRIMARY KEY, value TEXT NOT NULL CHECK (json_valid(value)));
CREATE TABLE cst_nodes (
  id INTEGER PRIMARY KEY,
  parent INTEGER REFERENCES cst_nodes(id),
  ord INTEGER NOT NULL CHECK (ord >= 0),
  kind TEXT NOT NULL,
  name TEXT NOT NULL,
  offset INTEGER NOT NULL CHECK (offset >= 0),
  length INTEGER NOT NULL CHECK (length >= 0),
  rel_offset INTEGER NOT NULL CHECK (rel_offset >= 0),
  first_token INTEGER NOT NULL,
  token_count INTEGER NOT NULL,
  leaf INTEGER NOT NULL CHECK (leaf IN (0, 1)),
  provenance TEXT NOT NULL,
  meta TEXT NOT NULL CHECK (json_valid(meta) AND length(CAST(meta AS BLOB)) <= 1024),
  UNIQUE (parent, ord)
);
CREATE TABLE tokens (
  id INTEGER PRIMARY KEY,
  offset INTEGER NOT NULL CHECK (offset >= 0),
  length INTEGER NOT NULL CHECK (length > 0),
  kind TEXT NOT NULL,
  name TEXT NOT NULL,
  node INTEGER NOT NULL UNIQUE REFERENCES cst_nodes(id),
  digest TEXT
);
CREATE TABLE views (
  id INTEGER PRIMARY KEY,
  view TEXT NOT NULL,
  name TEXT NOT NULL,
  file_offset INTEGER NOT NULL,
  file_length INTEGER NOT NULL,
  vaddr INTEGER NOT NULL,
  mem_length INTEGER NOT NULL,
  nobits INTEGER NOT NULL CHECK (nobits IN (0, 1)),
  relation TEXT NOT NULL,
  node INTEGER REFERENCES cst_nodes(id),
  alias_of INTEGER REFERENCES views(id),
  meta TEXT NOT NULL CHECK (json_valid(meta) AND length(CAST(meta AS BLOB)) <= 1024)
);
"""

NODE_COLS = ("id", "parent", "order", "kind", "name", "offset", "length", "rel_offset",
             "first_token", "token_count", "leaf", "provenance", "meta")
TOKEN_COLS = ("id", "offset", "length", "kind", "name", "node", "digest")
VIEW_COLS = ("id", "view", "name", "file_offset", "file_length", "vaddr", "mem_length",
             "nobits", "relation", "node", "alias_of", "meta")


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def to_sqlite(m, path):
    if os.path.exists(path):
        raise SystemExit(f"{path} exists")
    db = sqlite3.connect(path)
    db.execute("PRAGMA foreign_keys = ON")
    with db:
        db.executescript(SCHEMA_SQL)
        for key in ("schema", "input", "producer"):
            db.execute("INSERT INTO manifest VALUES (?, ?)", (key, canon(m[key])))

        def cell(row, col):
            v = row.get(col)
            return canon(v) if col == "meta" else (int(v) if isinstance(v, bool) else v)
        db.executemany(f"INSERT INTO cst_nodes VALUES ({','.join('?' * len(NODE_COLS))})",
                       ([cell(n, c) for c in NODE_COLS] for n in m["cst_nodes"]))
        db.executemany(f"INSERT INTO tokens VALUES ({','.join('?' * len(TOKEN_COLS))})",
                       ([cell(t, c) for c in TOKEN_COLS] for t in m["tokens"]))
        db.executemany(f"INSERT INTO views VALUES ({','.join('?' * len(VIEW_COLS))})",
                       ([cell(v, c) for c in VIEW_COLS] for v in m["views"]))
    db.close()


def to_json(path):
    db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    m = {k: json.loads(v) for k, v in db.execute("SELECT key, value FROM manifest")}

    def rows(table, cols, booleans):
        sql_cols = ", ".join('ord' if c == 'order' else c for c in cols)
        out = []
        for r in db.execute(f"SELECT {sql_cols} FROM {table} ORDER BY id"):
            row = dict(zip(cols, r))
            if "meta" in row:
                row["meta"] = json.loads(row["meta"])
            for b in booleans:
                row[b] = bool(row[b])
            if table == "tokens" and row["digest"] is None:
                del row["digest"]
            out.append(row)
        return out
    m["cst_nodes"] = rows("cst_nodes", NODE_COLS, ("leaf",))
    m["tokens"] = rows("tokens", TOKEN_COLS, ())
    m["views"] = rows("views", VIEW_COLS, ("nobits",))
    db.close()
    return m


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    cmd = sys.argv[1]
    if cmd == "to-sqlite" and len(sys.argv) == 4:
        with open(sys.argv[2]) as f:
            to_sqlite(json.load(f), sys.argv[3])
    elif cmd == "to-json" and len(sys.argv) == 3:
        sys.stdout.write(canon(to_json(sys.argv[2])) + "\n")
    elif cmd == "roundtrip" and len(sys.argv) == 3:
        with open(sys.argv[2]) as f:
            original = json.load(f)
        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "m.db")
            to_sqlite(original, db)
            back = to_json(db)
            size = os.path.getsize(db)
        same = canon(back) == canon(original)
        print(canon({"identical": same, "sqlite_bytes": size, "tokens": len(original["tokens"]),
                     "cst_nodes": len(original["cst_nodes"]), "views": len(original["views"])}))
        raise SystemExit(0 if same else 1)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
