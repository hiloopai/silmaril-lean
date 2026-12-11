-- Stock SQLite 3.54.1 with FTS5, in a fresh database.
.bail on
CREATE TEMP TABLE assertion(test TEXT PRIMARY KEY, ok INTEGER NOT NULL CHECK(ok=1));
INSERT INTO assertion VALUES ('version', sqlite_version()='3.54.1');

CREATE TABLE item(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  size INT AS (length(label)) STORED,
  label TEXT AS (typeof(id)) VIRTUAL
) STRICT;
INSERT INTO item DEFAULT VALUES;
CREATE VIEW sizes AS SELECT size FROM item;
CREATE TRIGGER item INSTEAD OF UPDATE OF size ON sizes
  WHEN OLD.size != NEW.size BEGIN SELECT NEW.size; END;
CREATE TABLE pair(a TEXT COLLATE NOCASE, b ANY, PRIMARY KEY(a DESC,b), UNIQUE(b)) WITHOUT ROWID;
CREATE UNIQUE INDEX mixed ON pair(a, length(b) DESC) WHERE b IS NOT NULL;
CREATE INDEX nonuniq ON item(label);
CREATE TABLE inline_desc(i INTEGER PRIMARY KEY DESC);
CREATE TABLE table_desc(i INTEGER, PRIMARY KEY(i DESC));
CREATE TABLE exact(k ANY PRIMARY KEY) STRICT, WITHOUT ROWID;
CREATE VIRTUAL TABLE doc USING fts5(payload);
INSERT INTO inline_desc VALUES(NULL),(NULL);
INSERT INTO table_desc VALUES(NULL);
INSERT INTO pair VALUES('a','000123');
INSERT INTO exact VALUES('000123');
ANALYZE;

INSERT INTO assertion VALUES
  ('chain', (SELECT id=1 AND label='integer' AND size=7 FROM item)),
  ('storage', (SELECT group_concat(hidden ORDER BY cid)='0,3,2' FROM pragma_table_xinfo('item'))),
  ('view', (SELECT size=7 FROM sizes)),
  ('trigger', (SELECT tbl_name='sizes' AND rootpage=0 FROM sqlite_schema
               WHERE name='item' AND type='trigger')),
  ('reserved PK slot', NOT EXISTS(SELECT 1 FROM sqlite_schema WHERE name='sqlite_autoindex_pair_1')),
  ('unique slot', (SELECT type='index' AND tbl_name='pair' AND rootpage>1 AND sql IS NULL
                   FROM sqlite_schema WHERE name='sqlite_autoindex_pair_2')),
  ('clustered key', (SELECT cid=0 AND "desc"=1 AND lower(coll)='nocase' AND key=1
                     FROM pragma_index_xinfo('pair') WHERE seqno=0)),
  ('partial unique', (SELECT partial=1 AND "unique"=1 AND origin='c'
                      FROM pragma_index_list('pair') WHERE name='mixed')),
  ('expression', (SELECT cid=-2 AND "desc"=1 AND key=1 FROM pragma_index_xinfo('mixed') WHERE seqno=1)),
  ('PK suffix', (SELECT group_concat(cid ORDER BY seqno)='1' FROM pragma_index_xinfo('mixed') WHERE key=0)),
  ('nonunique', (SELECT "unique"=0 FROM pragma_index_list('item') WHERE name='nonuniq')),
  ('rowid suffix', (SELECT cid=-1 AND key=0 FROM pragma_index_xinfo('nonuniq') WHERE seqno=1)),
  ('inline DESC', (SELECT count(*)=2 FROM inline_desc WHERE i IS NULL)),
  ('table DESC', (SELECT i=rowid AND i=1 FROM table_desc)),
  ('dynamic ANY', (SELECT typeof(b)='integer' FROM pair)),
  ('strict ANY', (SELECT typeof(k)='text' AND k='000123' FROM exact)),
  ('implicit catalog', NOT EXISTS(SELECT 1 FROM sqlite_schema WHERE name='sqlite_schema')),
  ('internal', (SELECT count(*)=2 FROM sqlite_schema WHERE name IN ('sqlite_sequence','sqlite_stat1'))),
  ('virtual', (SELECT type='table' AND rootpage=0 FROM sqlite_schema WHERE name='doc')),
  ('hidden', EXISTS(SELECT 1 FROM pragma_table_xinfo('doc') WHERE hidden=1)),
  ('shadow', (SELECT type='shadow' AND wr=1 FROM pragma_table_list WHERE name='doc_idx'));
-- Old records gain a visible default, and a VIRTUAL column needs no stored slot.
CREATE TEMP TABLE old_cookie AS SELECT schema_version AS cookie FROM pragma_schema_version;
ALTER TABLE item ADD COLUMN score INT DEFAULT 5;
ALTER TABLE item ADD COLUMN shown INT AS (score) VIRTUAL;
INSERT INTO assertion VALUES
  ('added columns', (SELECT score=5 AND shown=5 FROM item)),
  ('cookie', (SELECT schema_version<>cookie FROM pragma_schema_version, old_cookie));
SELECT count(*) AS passed FROM assertion;
