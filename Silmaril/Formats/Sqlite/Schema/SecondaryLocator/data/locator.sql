-- Regenerate with the pinned stock SQLite 3.54.1 shell in a fresh file.
.bail on
PRAGMA page_size=1024;
CREATE TABLE w(a TEXT COLLATE NOCASE, v INT, b INT,
               PRIMARY KEY(b DESC,a)) STRICT, WITHOUT ROWID;
CREATE INDEX same ON w(v, a COLLATE nocase DESC);
CREATE INDEX diff ON w(v, a COLLATE BINARY DESC);
CREATE UNIQUE INDEX allkey ON w(a DESC, b ASC);
CREATE INDEX plain ON w(v);
CREATE INDEX repeats ON w(v, b ASC, b DESC);
INSERT INTO w VALUES ('Alice',1,7),('Bob',2,9),('Cal',NULL,2),('Dee',NULL,3),('ace',NULL,3);

-- Capture metadata independently of the Lean declaration and slot map.
.mode list
SELECT sqlite_version();
SELECT s.name, s.rootpage, x.seqno, x.cid, x.name, x.desc, x.coll, x.key
  FROM sqlite_schema s, pragma_index_xinfo(s.name) x
  ORDER BY s.rootpage, x.seqno;
PRAGMA integrity_check;
