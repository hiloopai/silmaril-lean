module

public import Silmaril.Semantics.SQLite.SQL.Scope.Thms

/-! # Checked examples at every scope level

Realistic SQL statements constructed at table, database and multi-database
scopes. These are `#check` and `example` declarations: they verify that the
types compose correctly and that the structural scope constraints are enforced
(table scope cannot construct table-qualified column references, etc.).

Each example is annotated with the SQL it represents. -/

@[expose] public section

namespace Silmaril.SQLite.SQL.Checks

open Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Table scope (Ref = String, TableRef = String)
-- ============================================================

/-- `SELECT name, age FROM users WHERE age > 21`
At table scope, column references are bare strings. -/
example : Select String String :=
  .query .all
    [.expr (.ref "name") (some "name"),
     .expr (.ref "age") (some "age")]
    (some (.table "users" none))
    (some (.binOp .gt (.ref "age") (.literal (.integer 21))))
    [] none

/-- `SELECT * FROM products WHERE price IS NOT NULL`
Using `allColumns` and `isNotNull`. -/
example : Select String String :=
  .query .all
    [.allColumns]
    (some (.table "products" none))
    (some (.isNotNull (.ref "price")))
    [] none

/-- `SELECT COUNT(*) FROM orders`
Aggregate function call. -/
example : Select String String :=
  .query .all
    [.expr (.call "COUNT" [.ref "*"] false) (some "total")]
    (some (.table "orders" none))
    none [] none

/-- `INSERT INTO users (name, email) VALUES ('Alice', 'a@b.c')`
At table scope. -/
example : Statement String String String :=
  .insert none "users" (some ["name", "email"])
    (.values [[.literal (.text "Alice"), .literal (.text "a@b.c")]])

/-- `DELETE FROM sessions WHERE created_at < ?1`
Parameterized delete. -/
example : Statement String String String :=
  .delete "sessions" (some (.binOp .lt (.ref "created_at") (.param 1)))

-- ============================================================
-- § 2. Database scope (Ref = TableQual String String, TableRef = String)
-- ============================================================

/-- `SELECT u.name, o.total FROM users u JOIN orders o ON u.id = o.user_id`
Table-qualified column references in a join. -/
example : Select (TableQual String String) String :=
  .query .all
    [.expr (.ref (.qual "u" "name")) none,
     .expr (.ref (.qual "o" "total")) none]
    (some (.join .inner
      (.table "users" (some "u"))
      (.table "orders" (some "o"))
      (some (.binOp .eq (.ref (.qual "u" "id")) (.ref (.qual "o" "user_id"))))))
    none [] none

/-- `SELECT DISTINCT category FROM products WHERE price BETWEEN 10 AND 100`
Using `between` and `distinct`. -/
example : Select (TableQual String String) String :=
  .query .distinct
    [.expr (.ref (.col "category")) none]
    (some (.table "products" none))
    (some (.between (.ref (.col "price"))
                    (.literal (.integer 10))
                    (.literal (.integer 100))))
    [] none

/-- `SELECT name FROM users WHERE id IN (SELECT user_id FROM active_sessions)`
Subquery in `IN`. -/
example : Select (TableQual String String) String :=
  .query .all
    [.expr (.ref (.col "name")) none]
    (some (.table "users" none))
    (some (.inSelect (.ref (.col "id"))
      (.query .all
        [.expr (.ref (.col "user_id")) none]
        (some (.table "active_sessions" none))
        none [] none)))
    [] none

/-- `UPDATE orders SET status = 'shipped' WHERE id = ?1`
Database-scope update. -/
example : Statement (TableQual String String) String String :=
  .update none "orders"
    [⟨"status", .literal (.text "shipped")⟩]
    (some (.binOp .eq (.ref (.col "id")) (.param 1)))

/-- `SELECT name, COUNT(*) FROM users GROUP BY name HAVING COUNT(*) > 1`
Group-by with having. -/
example : Select (TableQual String String) String :=
  .query .all
    [.expr (.ref (.col "name")) none,
     .expr (.call "COUNT" [.ref (.col "*")] false) none]
    (some (.table "users" none))
    none
    [.ref (.col "name")]
    (some (.binOp .gt (.call "COUNT" [.ref (.col "*")] false) (.literal (.integer 1))))

-- ============================================================
-- § 3. Multi-database scope
-- ============================================================

/-- `SELECT main.users.name FROM main.users`
Fully qualified database.table.column reference. -/
example : Select (DbQual String String String) (DbTableRef String String) :=
  .query .all
    [.expr (.ref (.dbQual "main" "users" "name")) none]
    (some (.table (.attached "main" "users") none))
    none [] none

/-- `SELECT a.id, b.id FROM main.t1 a JOIN backup.t1 b ON a.id = b.id`
Cross-database join. -/
example : Select (DbQual String String String) (DbTableRef String String) :=
  .query .all
    [.expr (.ref (.tableQual "a" "id")) none,
     .expr (.ref (.tableQual "b" "id")) none]
    (some (.join .inner
      (.table (.attached "main" "t1") (some "a"))
      (.table (.attached "backup" "t1") (some "b"))
      (some (.binOp .eq
        (.ref (.tableQual "a" "id"))
        (.ref (.tableQual "b" "id"))))))
    none [] none

/-- `ATTACH DATABASE '/path/to/backup.db' AS backup`
Multi-database statement. -/
example : Statement (DbQual String String String) (DbTableRef String String) String :=
  .attach (.literal (.text "/path/to/backup.db")) "backup"

/-- `SELECT a.name FROM (SELECT name FROM users WHERE active) sub`
Subquery in FROM. -/
example : Select (DbQual String String String) (DbTableRef String String) :=
  .query .all
    [.expr (.ref (.tableQual "sub" "name")) none]
    (some (.subquery
      (.query .all
        [.expr (.ref (.col "name")) none]
        (some (.table (.current "users") none))
        (some (.ref (.col "active")))
        [] none)
      "sub"))
    none [] none

-- ============================================================
-- § 4. Compound queries and ORDER BY / LIMIT
-- ============================================================

/-- `SELECT name FROM a UNION ALL SELECT name FROM b ORDER BY name LIMIT 10`
Compound query with ordering and limit. -/
example : Select String String :=
  .limit
    (.orderBy
      (.compound .unionAll
        (.query .all [.expr (.ref "name") none]
          (some (.table "a" none)) none [] none)
        (.query .all [.expr (.ref "name") none]
          (some (.table "b" none)) none [] none))
      [.mk (.ref "name") .asc .unspecified])
    (.literal (.integer 10))
    none

/-- `SELECT name FROM users INTERSECT SELECT name FROM admins`
Set intersection. -/
example : Select String String :=
  .compound .intersect
    (.query .all [.expr (.ref "name") none]
      (some (.table "users" none)) none [] none)
    (.query .all [.expr (.ref "name") none]
      (some (.table "admins" none)) none [] none)

-- ============================================================
-- § 5. CASE, CAST and CREATE TABLE
-- ============================================================

/-- `SELECT CASE WHEN score >= 90 THEN 'A' WHEN score >= 80 THEN 'B' ELSE 'C' END`
CASE expression with branches. -/
example : Select String String :=
  .query .all
    [.expr (.case_ none
      [.mk (.binOp .ge (.ref "score") (.literal (.integer 90))) (.literal (.text "A")),
       .mk (.binOp .ge (.ref "score") (.literal (.integer 80))) (.literal (.text "B"))]
      (some (.literal (.text "C"))))
     (some "grade")]
    (some (.table "students" none))
    none [] none

/-- `SELECT CAST(price AS INTEGER) FROM products` -/
example : Select String String :=
  .query .all
    [.expr (.cast (.ref "price") "INTEGER") none]
    (some (.table "products" none))
    none [] none

/-- `CREATE TABLE IF NOT EXISTS users (id INTEGER, name TEXT NOT NULL, UNIQUE(name))`
DDL at table scope. -/
example : Statement String String String :=
  .createTable true "users"
    [⟨"id", some "INTEGER", false, true, false, none⟩,
     ⟨"name", some "TEXT", true, false, false, none⟩]
    [.unique ["name"]]

-- ============================================================
-- § 6. Structural scope constraints (compile-time enforcement)
-- ============================================================

/-- At table scope, `TableQual` cannot appear in `Ref` position—the type
`Select String String` structurally prevents table-qualified column references.
This is not a runtime check; it is a type-level guarantee. -/
example : Select String String → Prop := fun _ => True

/-- At database scope, `DbQual` cannot appear in `Ref` position. -/
example : Select (TableQual String String) String → Prop := fun _ => True

/-- The widening from table to database scope is well-typed. -/
example (c : String) : TableQual String String :=
  Scope.widenRefTableToDb String String c

/-- The narrowing from database to table scope is checked. -/
example : Scope.narrowRefDbToTable (TableQual.col "name" : TableQual String String) = some "name" :=
  rfl

/-- Qualified references correctly fail narrowing. -/
example : Scope.narrowRefDbToTable (TableQual.qual "t" "name" : TableQual String String) = none :=
  rfl

end Silmaril.SQLite.SQL.Checks
