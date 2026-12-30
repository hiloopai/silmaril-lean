-- Run each named block on a fresh SQLite 3.54.1 :memory: connection.
-- Keep that connection open through the whole block (inmemorydb.html 138–143).
-- Inputs use small integers and nullable INT keys in STRICT tables
-- (lang_expr.html 2760–2763, stricttables.html 162–181, lang_insert.html 2897–2906).
-- Compare bags except with ORDER BY (lang_select.html 11427–11434, 15911–15931).

-- Join pairs and NULL comparisons (lang_select.html 11123–11148, lang_expr.html 2576–2597).
-- case join-duplicates
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
CREATE TABLE u(k INT) STRICT;
INSERT INTO u VALUES(7),(7);
SELECT t.id FROM t JOIN u ON t.k=u.k;

-- case join-empty-right
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
CREATE TABLE u(k INT) STRICT;
SELECT t.id FROM t JOIN u ON t.k=u.k;

-- case join-empty-left
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
CREATE TABLE u(k INT) STRICT;
INSERT INTO u VALUES(7),(7);
SELECT t.id FROM t JOIN u ON t.k=u.k;

-- case join-null
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,NULL),(2,7),(3,9);
CREATE TABLE u(k INT) STRICT;
INSERT INTO u VALUES(NULL),(7);
SELECT t.id FROM t JOIN u ON t.k=u.k;

-- Total and groups (lang_select.html 11288–11311, 11333–11337, lang_aggfunc.html 2477–2481).
-- case count-populated
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
SELECT count(*) FROM t;
SELECT k,count(*) FROM t GROUP BY k;

-- case count-empty
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
SELECT count(*) FROM t;
SELECT k,count(*) FROM t GROUP BY k;

-- case count-null
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,NULL),(2,7),(3,NULL);
SELECT count(*) FROM t;
SELECT k,count(*) FROM t GROUP BY k;

-- Distinct keys and ordered prefixes (lang_select.html 11427–11439, 15924–15938, 16003–16012).
-- case distinct-order-limit
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
SELECT DISTINCT k FROM t;
SELECT id FROM t ORDER BY id;
SELECT id FROM t ORDER BY id DESC;
SELECT id FROM t LIMIT 0;
SELECT DISTINCT k FROM t ORDER BY k LIMIT 1;
SELECT DISTINCT k FROM t ORDER BY k LIMIT 2;
SELECT k FROM t ORDER BY k LIMIT 1;
SELECT k FROM t ORDER BY k LIMIT 2;

-- case distinct-null
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,NULL),(2,7),(3,NULL);
SELECT DISTINCT k FROM t;
SELECT id FROM t ORDER BY k,id;
SELECT id FROM t LIMIT 0;
SELECT DISTINCT k FROM t ORDER BY k LIMIT 1;
SELECT DISTINCT k FROM t ORDER BY k LIMIT 2;

-- case order-shuffled
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(3,9),(1,7),(2,7);
SELECT id FROM t ORDER BY id;
SELECT id FROM t ORDER BY id DESC;

-- NULL tests (lang_expr.html 2576–2597, lang_select.html 11101–11103, 11238–11242).
-- case null-scalar
SELECT NULL=0, NULL IS NULL;

-- case null-predicates
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,NULL),(2,7),(3,NULL);
SELECT NULL=0, NULL IS NULL;
SELECT id FROM t WHERE k=NULL;
SELECT id FROM t WHERE k IS NULL;

-- INT affinity and unary plus (sqlite3.c 24516–24535, 128370–128380, 128408–128413,
-- datatype3.html 471–491, 606–608, 628–648, lang_expr.html 2543–2545).
-- case affinity
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
SELECT id FROM t WHERE k='7';
SELECT id FROM t WHERE +k='7';
SELECT k,+k FROM t;

-- ASCII comparisons (datatype3.html 788–797, 829–832).
-- case collation
SELECT 'a'='A' COLLATE BINARY;
SELECT 'a'='A' COLLATE NOCASE;

-- Same-connection visibility and rollback (isolation.html 284–287,
-- lang_transaction.html 257–265, lang_savepoint.html 314–315).
-- case rollback-empty
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
SELECT id,k FROM t;
BEGIN;
INSERT INTO t VALUES(1,7);
SELECT id,k FROM t;
ROLLBACK;
SELECT id,k FROM t;

-- case rollback-populated
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
SELECT id,k FROM t;
BEGIN;
INSERT INTO t VALUES(4,7);
SELECT id,k FROM t;
ROLLBACK;
SELECT id,k FROM t;
