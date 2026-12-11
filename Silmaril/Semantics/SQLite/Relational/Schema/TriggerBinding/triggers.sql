-- Empty database, SQLite 3.54.1 shell. Trace only the statements under test.
.bail on
CREATE TEMP TABLE assertions(ok INTEGER NOT NULL CHECK(ok=1));
INSERT INTO assertions VALUES(sqlite_version()='3.54.1');
CREATE TABLE counter(a INT, b INT) STRICT;
INSERT INTO counter VALUES(1,0);
CREATE TRIGGER mixed AFTER UPDATE OF ghost,A,a ON COUNTER
WHEN NOT(oLd.a=NEW.A) BEGIN SELECT OLD.a; SELECT NEW.a; END;
CREATE TRIGGER dormant AFTER UPDATE OF ghost ON counter BEGIN SELECT NEW.b; END;
INSERT INTO assertions VALUES
  ((SELECT type='trigger' AND tbl_name='COUNTER' AND rootpage=0
    AND instr(sql,'UPDATE OF ghost,A,a')>0 FROM sqlite_schema WHERE name='mixed')),
  ((SELECT instr(sql,'UPDATE OF ghost')>0 FROM sqlite_schema WHERE name='dormant'));

-- Different column, same-value assignment, changed value, NULL condition.
.trace stdout --stmt
UPDATE counter SET b=1;
UPDATE counter SET a=a;
UPDATE counter SET a=2;
UPDATE counter SET a=NULL;
.trace off

-- An implicit rowid assignment is outside the named-position profile.
CREATE TRIGGER by_rowid AFTER UPDATE OF rowid ON counter BEGIN SELECT NEW.b; END;
.trace stdout --stmt
UPDATE counter SET rowid=rowid;
.trace off
DROP TRIGGER by_rowid;

-- Check INSERT/DELETE images and a renamed view output.
CREATE TRIGGER ins AFTER INSERT ON counter BEGIN SELECT NEW.a; END;
CREATE TRIGGER del AFTER DELETE ON counter BEGIN SELECT OLD.b; END;
CREATE VIEW v(total) AS SELECT b FROM counter;
CREATE TRIGGER see INSTEAD OF INSERT ON v BEGIN SELECT NEW.total; END;
.trace stdout --stmt
INSERT INTO counter VALUES(9,2);
DELETE FROM counter WHERE a=9;
INSERT INTO v VALUES(42);
.trace off
INSERT INTO assertions VALUES
  ((SELECT count(*)=1 FROM counter)),
  ((SELECT a IS NULL AND b=1 FROM counter)),
  ((SELECT tbl_name='v' AND rootpage=0 FROM sqlite_schema WHERE name='see'));

-- After DDL the same OF spelling can match. Drop mixed to avoid depending
-- on ordering among triggers. Compare an UPDATE without OF.
DROP TRIGGER mixed;
ALTER TABLE counter ADD COLUMN ghost INT;
.trace stdout --stmt
UPDATE counter SET ghost=7;
.trace off
CREATE TRIGGER wildcard AFTER UPDATE ON counter BEGIN SELECT OLD.b; END;
.trace stdout --stmt
UPDATE counter SET b=1;
.trace off

-- These declarations persist. Prepare the corresponding DML separately.
CREATE TRIGGER bad_insert AFTER INSERT ON counter BEGIN SELECT OLD.a; END;
CREATE TRIGGER bad_delete AFTER DELETE ON counter WHEN NEW.a BEGIN SELECT OLD.b; END;
CREATE TRIGGER bad_read AFTER UPDATE OF a ON counter
BEGIN SELECT NEW.b; SELECT ifnull(1,NEW.missing); END;
CREATE TRIGGER bad_name INSTEAD OF INSERT ON v BEGIN SELECT NEW.b; END;
INSERT INTO assertions VALUES
  ((SELECT count(*)=4 FROM sqlite_schema WHERE type='trigger' AND name GLOB 'bad_*'
    AND rootpage=0 AND sql IS NOT NULL));
SELECT count(*) AS passed FROM assertions;
