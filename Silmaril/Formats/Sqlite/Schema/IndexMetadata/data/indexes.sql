-- Run once against an empty main database with stock SQLite 3.54.1.
.bail on
PRAGMA page_size=1024;
CREATE TABLE "events"("ID" INTEGER PRIMARY KEY, "label" TEXT NOT NULL, "rank" INT) STRICT;
CREATE UNIQUE INDEX by_label ON events(label COLLATE NOCASE DESC, rank ASC);
CREATE INDEX by_rank ON events(rank DESC, label COLLATE RTRIM, rank ASC);
CREATE INDEX folded ON events(lower(label));
CREATE INDEX positive ON events(rank) WHERE rank > 0;
CREATE TABLE legacy(word TEXT COLLATE NOCASE, seq INT, UNIQUE(seq DESC, word));
CREATE TABLE clustered(a TEXT, b INT, PRIMARY KEY(a,b)) WITHOUT ROWID;
CREATE INDEX other ON clustered(b);

-- Freeze just the introspection fields needed by the adapter in two
-- ordinary tables. Their contents are fixture evidence, never trusted
-- metadata in arbitrary databases.
CREATE TABLE summaries AS
  SELECT s.tbl_name AS owner, il.name, il."unique" AS is_unique, il.origin, il.partial
  FROM sqlite_schema s JOIN pragma_index_list(s.tbl_name,'main') il ON il.name=s.name
  WHERE s.type='index' ORDER BY s.rowid;
CREATE TABLE terms AS
  SELECT l.name AS idx, x.seqno, x.cid, x.name, x."desc" AS descending, x.coll, x.key
  FROM summaries l JOIN pragma_index_xinfo(l.name,'main') x ORDER BY l.rowid, x.seqno;

SELECT type,name,tbl_name,rootpage,quote(sql) FROM sqlite_schema ORDER BY rowid;
SELECT * FROM summaries ORDER BY rowid;
SELECT * FROM terms ORDER BY rowid;
PRAGMA integrity_check;
