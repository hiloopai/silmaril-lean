module

import Silmaril.Semantics.Relational.Select.Defs

/-! Kernel-checked examples for the typed SELECT-WHERE fragment.

Each example uses `native_decide`-free `rfl` or `decide` to confirm that
evaluation computes the expected result. The examples cover:

1. **No-FROM constants**: `SELECT 1, 2` with no table, yielding one row.
2. **Empty table filtering**: `SELECT c0 FROM t WHERE c0 = 5` on an empty table.
3. **Single-table filtering**: `SELECT c0 FROM t WHERE c0 = 5` on a populated table.
4. **Multi-table predicate (join-like)**: `SELECT t0.c0, t1.c0 FROM t0, t1 WHERE t0.c0 = t1.c0`.
5. **Ambiguity prevention**: qualified refs with binder indices distinguish self-join columns.
-/

namespace Silmaril.Relational.Select.Examples

/-! ### Example 1: No-FROM constants — `SELECT 1, 2` -/

/-- `SELECT 1, 2` with `WHERE TRUE` (implicit). -/
private def selectConstants : Select0 Nat where
  projection := [.lit 1, .lit 2]
  predicate := .tt

/-- Always-equal comparison for the constant case. -/
private def eqNat : Nat → Nat → Option Bool := fun a b => some (a == b)

example : evalSelect0 id eqNat selectConstants = [[1, 2]] := rfl

/-- `SELECT 1 WHERE FALSE` produces an empty result. -/
private def selectConstantsFalse : Select0 Nat where
  projection := [.lit 1]
  predicate := .ff

example : evalSelect0 id eqNat selectConstantsFalse = [] := rfl

/-- `SELECT 1 WHERE UNKNOWN` also produces an empty result
(three-valued: only `some true` keeps). -/
private def selectConstantsUnknown : Select0 Nat where
  projection := [.lit 1]
  predicate := .unk

example : evalSelect0 id eqNat selectConstantsUnknown = [] := rfl

/-! ### Example 2: Empty table filtering -/

/-- `SELECT c0 FROM t WHERE c0 = 5` on an empty single-column table. -/
private def selectFromEmpty : Select1 1 Nat where
  projection := [.col ⟨0, Nat.zero_lt_one⟩]
  predicate := .cmp (.col ⟨0, Nat.zero_lt_one⟩) (.lit 5)

/-- Flattened evaluation: each row is `[value]` for a width-1 table. -/
private def evalFlat (q : Select1 1 Nat)
    (rows : List (List Nat)) : List (List Nat) :=
  let filtered := rows.filter fun row =>
    q.predicate.eval (fun col => row.getD col.val 0) id eqNat == some true
  filtered.map fun row =>
    q.projection.map fun e => e.eval (fun col => row.getD col.val 0) id

example : evalFlat selectFromEmpty [] = [] := rfl

/-! ### Example 3: Single-table filtering -/

/-- Table with rows: [3], [5], [5], [7]. -/
private def singleTable : List (List Nat) := [[3], [5], [5], [7]]

example : evalFlat selectFromEmpty singleTable = [[5], [5]] := rfl

/-! ### Example 4: Multi-table predicate (join-like condition) -/

/-- `SELECT t0.c0, t1.c0 FROM t0, t1 WHERE t0.c0 = t1.c0`
Two tables, each with one column. -/
private def selectJoin : SelectN Nat where
  schemas := [1, 1]
  projection := [
    .col ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    .col ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  ]
  predicate := .cmp
    (.col ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    (.col ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)

/-- t0 = [[1], [2]], t1 = [[2], [3]].
Cartesian product: [[1],[2]], [[1],[3]], [[2],[2]], [[2],[3]].
Only [[2],[2]] has t0.c0 = t1.c0. -/
example : evalSelectN (V := Nat) id eqNat selectJoin [[[1], [2]], [[2], [3]]] = [[2, 2]] := rfl

/-! ### Example 5: Ambiguity prevention via binder indices -/

/-- Self-join: `SELECT t0.c0, t1.c0 FROM t, t WHERE t0.c0 = t1.c0`
Both FROM entries have the same schema (width 1), but binder indices 0 and 1
distinguish them. The type system forces the qualified reference to name which
copy of the table is meant. -/
private def selfJoin : SelectN Nat where
  schemas := [1, 1]
  projection := [
    .col ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    .col ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  ]
  predicate := .cmp
    (.col ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    (.col ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)

/-- Self-join of [[1], [2]] with itself.
Product: [[1],[1]], [[1],[2]], [[2],[1]], [[2],[2]].
Matching: [[1],[1]], [[2],[2]]. -/
example : evalSelectN (V := Nat) id eqNat selfJoin [[[1], [2]], [[1], [2]]] =
    [[1, 1], [2, 2]] := rfl

/-! ### Example 6: Lift 0→N commutation -/

/-- The lift of `selectConstants` into `SelectN` evaluates identically. -/
example : evalSelectN (V := Nat) id eqNat (lift0N selectConstants) []
    = ([[1, 2]] : List (List Nat)) := rfl

/-- Check that lift0N of a false-predicate query also gives []. -/
example : evalSelectN (V := Nat) id eqNat (lift0N selectConstantsFalse) [] = [] := rfl

/-! ### Example 7: Lift 1→N commutation -/

/-- `lift1N selectFromEmpty` has schemas = [1], same as a singleton. -/
example : (lift1N selectFromEmpty).schemas = [1] := rfl

/-! ### Example 8: Lift 0→1 preserves semantics on a singleton row -/

/-- The lift of `selectConstants` into `Select1 0` (zero-width table) gives
the same result when evaluated on a one-row table. -/
private def liftedTo1 : Select1 0 Nat := lift01 selectConstants

/-- Evaluation on a single row table (the row has zero columns). -/
private def evalWidth0 (q : Select1 0 Nat) (rows : List (List Nat)) : List (List Nat) :=
  let filtered := rows.filter fun _ =>
    q.predicate.eval (fun col => Fin.elim0 col) id eqNat == some true
  filtered.map fun _ =>
    q.projection.map fun e => e.eval (fun col => Fin.elim0 col) id

/-- One empty row in, one result row out. -/
example : evalWidth0 liftedTo1 [[]] = [[1, 2]] := rfl

/-- Zero rows in, zero rows out (the singleton precondition matters). -/
example : evalWidth0 liftedTo1 [] = [] := rfl

end Silmaril.Relational.Select.Examples
