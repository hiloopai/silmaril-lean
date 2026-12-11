-- Run with the pinned stock shell in an empty directory.
.bail on
.open strict.db
PRAGMA page_size=512;
CREATE TABLE "Ledger"("note" TEXT NOT NULL, "ID" INTEGER PRIMARY KEY, "qty" REAL, "v" ANY) STRICT;
CREATE TABLE "Log"("rowid" INT, "data" BLOB) STRICT;
INSERT INTO Ledger VALUES('abc', -7, 12.0, '000123');
INSERT INTO Log VALUES(42, X'80');
SELECT type,name,tbl_name,rootpage,sql FROM sqlite_schema ORDER BY rowid;
SELECT rowid,ID,typeof(qty),typeof(v) FROM Ledger;
SELECT _rowid_,rowid FROM Log;
PRAGMA integrity_check;

.open richer.db
PRAGMA page_size=512;
CREATE TABLE "ok"("x" INT) STRICT;
CREATE TABLE t(a TEXT UNIQUE, b INT AS (length(a)) STORED) STRICT;
CREATE INDEX i ON t(lower(a) DESC) WHERE b>0;
SELECT type,name,tbl_name,rootpage,quote(sql) FROM sqlite_schema ORDER BY rowid;
PRAGMA integrity_check;

.open generated.db
PRAGMA page_size=512;
CREATE TABLE "t"("a" INT, "b" INT AS ("a") STORED) STRICT;
INSERT INTO t(a) VALUES(8);
SELECT b FROM t;
PRAGMA integrity_check;
