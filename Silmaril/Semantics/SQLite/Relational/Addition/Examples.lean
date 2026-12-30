module

import Silmaril.Semantics.SQLite.Relational.Substitution.Defs
import Silmaril.Prelude.SQLite.Number.Defs

/-!
# Literal addition after parsing

Match A01–A10 in `tests/semantics/sqlite-query-families/addition.sql` (lines 1–40).
Each check evaluates a `Substitution.ClosedExpr` with
`Substitution.ClosedExpr.eval`.
The runner compares A01–A09 with SQLite and pins A10 separately
(`check.py` lines 149–174). Review SQL and tree shapes by hand.
The SQL-only spellings S01–S04 have no corresponding tree checks here.
-/

namespace Silmaril.SQLite.Relational.Addition.Examples

open Silmaril.SQLite.Relational.Substitution

private abbrev lit (n : Int64) : ClosedExpr := .litValue (.integer n)
private abbrev add (l r : ClosedExpr) : ClosedExpr := .arith .add l r
private abbrev eval := ClosedExpr.eval (fun _ => none)

private structure TreeCase where
  tree : ClosedExpr
  expected : SqlValue
  checked : eval tree = .ok expected

-- A01 | SELECT 1+1; | Handwritten tree.
private def a01 : TreeCase := ⟨add (lit 1) (lit 1), .integer 2, rfl⟩

-- A02 | SELECT 0; | Handwritten tree.
private def a02 : TreeCase := ⟨lit 0, .integer 0, rfl⟩

-- A03 | SELECT 12+(3+4); | Handwritten tree.
private def a03 : TreeCase := ⟨add (lit 12) (add (lit 3) (lit 4)), .integer 19, rfl⟩

-- A04 | SELECT (1+2)+3; | Handwritten tree.
private def a04 : TreeCase := ⟨add (add (lit 1) (lit 2)) (lit 3), .integer 6, rfl⟩

-- A05 | SELECT 1+(2+3); | Handwritten tree.
private def a05 : TreeCase := ⟨add (lit 1) (add (lit 2) (lit 3)), .integer 6, rfl⟩

-- A06 | SELECT 40+2; | Handwritten tree.
private def a06 : TreeCase := ⟨add (lit 40) (lit 2), .integer 42, rfl⟩

-- A07 | SELECT 9223372036854775807; | Handwritten tree.
private def a07 : TreeCase := ⟨lit 9223372036854775807, .integer Int64.maxValue, rfl⟩

-- A08 | SELECT 9223372036854775807+0; | Handwritten tree.
private def a08 : TreeCase := ⟨add (lit 9223372036854775807) (lit 0), .integer Int64.maxValue, rfl⟩

-- A09 | SELECT 9223372036854775806+1; | Handwritten tree.
private def a09 : TreeCase := ⟨add (lit 9223372036854775806) (lit 1), .integer Int64.maxValue, rfl⟩

-- A10 | SELECT 9223372036854775807+1; | Handwritten tree.
-- Known difference. `Substitution.sqlArith` uses `Int64` addition.
-- See `Int64.toInt_add` for the result on overflow.
-- SQLite 3.54.1 switches to floating point (lang_expr.html lines 2564–2567).
private def a10 : TreeCase := ⟨add (lit 9223372036854775807) (lit 1), .integer Int64.minValue, rfl⟩

private structure NumberCase where
  lhs : Number
  rhs : Number
  expected : Number?
  checked : Number.add? lhs rhs = expected

-- Check the same operands directly with Number.add?. The REAL bits for 2^63
-- also occur in `Number.neg`
-- (docs/projects/formats/sqlite-arithmetic.md lines 65–68 and 74–75).
private def overflow : NumberCase :=
  ⟨.integer Int64.maxValue, .integer 1,
   some (.real ⟨0x43e0000000000000, by decide +kernel⟩), by decide +kernel⟩

end Silmaril.SQLite.Relational.Addition.Examples
