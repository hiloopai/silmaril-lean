-- Run on an empty database with the pinned SQLite 3.54.1 shell.
.bail on
CREATE TEMP TABLE assertions(ok INTEGER NOT NULL CHECK(ok=1));
INSERT INTO assertions VALUES(sqlite_version()='3.54.1');

CREATE TABLE stock(label TEXT COLLATE nocase, qty INT) STRICT;
INSERT INTO stock VALUES('Alice',2), (NULL,2), ('outside',3);
CREATE VIEW sized(n,item,total) AS
  SELECT length(LABEL) AS len, LABEL AS raw, qty AS q FROM STOCK WHERE qty=2;
CREATE VIEW labeled AS
  SELECT length(LABEL) AS len, LABEL AS raw, qty AS q FROM STOCK WHERE qty=2;
CREATE TRIGGER see_total INSTEAD OF INSERT ON sized BEGIN SELECT NEW.total; END;

INSERT INTO assertions VALUES
  ((SELECT type='view' AND tbl_name='sized' AND rootpage=0 AND sql IS NOT NULL
    FROM sqlite_schema WHERE name='sized')),
  ((SELECT type='trigger' AND tbl_name='sized' AND rootpage=0 AND sql IS NOT NULL
    FROM sqlite_schema WHERE name='see_total')),
  ((SELECT group_concat(name||':'||type ORDER BY cid)='n:,item:TEXT,total:INT'
    FROM pragma_table_info('sized'))),
  ((SELECT group_concat(name ORDER BY cid)='len,raw,q' FROM pragma_table_info('labeled'))),
  ((SELECT count(*)=2 FROM sized)),
  ((SELECT n=5 AND NOT(n='5') AND item='alice' AND total='2'
    FROM sized WHERE item IS NOT NULL)),
  ((SELECT n IS NULL AND total=2 FROM sized WHERE item IS NULL));

-- The model refuses these output names. SQLite rewrites them.
CREATE VIEW dup(n,N,q) AS
  SELECT length(label) AS len, label AS raw, qty AS q FROM stock WHERE qty=2;
CREATE VIEW boolName(n,"TRUE",q) AS
  SELECT length(label) AS len, label AS raw, qty AS q FROM stock WHERE qty=2;
INSERT INTO assertions VALUES
  ((SELECT group_concat(name ORDER BY cid)='n,N:1,q' FROM pragma_table_info('dup'))),
  ((SELECT group_concat(name ORDER BY cid)='n,column2,q' FROM pragma_table_info('boolName')));

-- Bad width survives CREATE. Test SELECT separately.
CREATE VIEW short(n) AS
  SELECT length(label) AS len, label AS raw, qty AS q FROM stock WHERE qty=2;
INSERT INTO assertions VALUES
  (EXISTS(SELECT 1 FROM sqlite_schema WHERE name='short' AND type='view'));
SELECT count(*) AS passed FROM assertions;
