-- Run on an empty database with the pinned stock SQLite 3.54.1 shell.
.bail on
CREATE TEMP TABLE assertions(ok INTEGER NOT NULL CHECK(ok=1));
INSERT INTO assertions VALUES(sqlite_version()='3.54.1');

CREATE TABLE demo(
  raw ANY,
  saved ANY AS (ifnull(live,7)) STORED,
  live ANY AS (ifnull(raw,raw)) VIRTUAL
) STRICT;
INSERT INTO demo(raw) VALUES(NULL),('00042');
INSERT INTO assertions VALUES
  ((SELECT group_concat(hidden ORDER BY cid)='0,3,2' FROM pragma_table_xinfo('demo'))),
  ((SELECT raw IS NULL AND saved=7 AND live IS NULL FROM demo WHERE rowid=1)),
  ((SELECT raw='00042' AND saved='00042' AND live='00042' AND typeof(saved)='text'
    FROM demo WHERE rowid=2));

-- SQLite accepts this DDL. Test the failing INSERT separately.
CREATE TABLE cycle(
  raw ANY,
  saved ANY AS (ifnull(raw,live)) STORED,
  live ANY AS (saved) VIRTUAL
) STRICT;
INSERT INTO assertions VALUES(EXISTS(SELECT 1 FROM sqlite_schema WHERE name='cycle'));
SELECT count(*) AS passed FROM assertions;
