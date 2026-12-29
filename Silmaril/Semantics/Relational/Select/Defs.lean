module

public import Silmaril.Semantics.Relational.Scan.Defs

/-!
# Typed SELECT-WHERE fragment

A minimal typed SELECT-WHERE language for SQL, parametric in table and column
names and in value kinds. Three levels capture the FROM-clause arity:

- **`Select0`**: no FROM clause — one empty input row, constant expressions only.
- **`Select1`**: exactly one FROM table — columns resolve by position in that table.
- **`SelectN`**: zero or more FROM tables — columns carry a table qualifier (binder
  index into the FROM list) and a column position within that table.

Shared grammar (`Expr`, `Pred`) is factored out and parameterised by the
column-reference type. Injections `lift01`, `lift0N`, `lift1N` embed smaller
fragments into the general one, with explicit singleton semantics for `lift01`
(one distinguished table, not an arbitrary choice).

## Semantics

- **No FROM**: the query runs against a single empty input row (zero columns).
  Every expression is constant; `WHERE true` keeps that row.
- **One FROM**: columns are `Fin schema.width` positions. The predicate filters
  the table; projection selects output columns.
- **Many FROM**: the input is the Cartesian product of all FROM tables. Each
  column reference is `(tableIndex, columnIndex)`. Duplicates are preserved
  (bag semantics); output order follows the product order.

Predicates use `Option Bool` (three-valued): `some true` keeps, everything else
discards. `Pred.tt` is `truth (some true)`, usable for unfiltered queries.
-/

@[expose] public section

namespace Silmaril.Relational.Select

/-! ### Shared expression and predicate grammar -/

/-- A scalar expression over column references of type `Col`, with literal
values of type `Lit`. This is intentionally minimal: column reference,
literal constant, and nothing else. Extensions (arithmetic, functions) belong
to richer fragments that embed into the scoped AST. -/
inductive Expr (Col Lit : Type*) where
  | col (ref : Col)
  | lit (value : Lit)

/-- A predicate over column references, with three-valued (`Option Bool`)
literals. `truth (some true)` is the SQL `TRUE`; `truth none` is `UNKNOWN`.
`not`, `and`, `or` follow SQL three-valued logic at the semantic level;
the AST is structural. -/
inductive Pred (Col Lit : Type*) where
  | truth (value : Option Bool)
  | cmp (left right : Expr Col Lit)
  | not (inner : Pred Col Lit)
  | and (left right : Pred Col Lit)
  | or (left right : Pred Col Lit)

namespace Pred

variable {Col Lit : Type*}

/-- The always-true predicate, for unfiltered queries (SELECT … with no WHERE). -/
abbrev tt : Pred Col Lit := .truth (some true)

/-- The always-false predicate. -/
abbrev ff : Pred Col Lit := .truth (some false)

/-- The always-unknown predicate. -/
abbrev unk : Pred Col Lit := .truth none

end Pred

section MapCol

variable {Col₁ Col₂ Lit : Type*}

/-- Map over column references in an expression. -/
def Expr.mapCol (f : Col₁ → Col₂) : Expr Col₁ Lit → Expr Col₂ Lit
  | .col ref => .col (f ref)
  | .lit v => .lit v

/-- Map over column references in a predicate. -/
def Pred.mapCol (f : Col₁ → Col₂) : Pred Col₁ Lit → Pred Col₂ Lit
  | .truth v => .truth v
  | .cmp l r => .cmp (l.mapCol f) (r.mapCol f)
  | .not p => .not (p.mapCol f)
  | .and l r => .and (l.mapCol f) (r.mapCol f)
  | .or l r => .or (l.mapCol f) (r.mapCol f)

end MapCol

/-! ### Level 0: No FROM clause -/

/-- A SELECT with no FROM clause. Expressions are literals only (no column
references — the column reference type is `Empty`). The projection lists
the output expressions; the predicate filters the single empty input row. -/
structure Select0 (Lit : Type*) where
  /-- Output expressions (all literals, since there are no columns). -/
  projection : List (Expr Empty Lit)
  /-- WHERE clause. With no columns, only `truth` values and literal
  comparisons are meaningful. -/
  predicate : Pred Empty Lit

/-! ### Level 1: Exactly one FROM table -/

/-- A SELECT over exactly one FROM table. Column references are positions
(`Fin width`) in that table's schema. -/
structure Select1 (width : Nat) (Lit : Type*) where
  projection : List (Expr (Fin width) Lit)
  predicate : Pred (Fin width) Lit

/-! ### Level N: Zero or more FROM tables -/

/-- A qualified column reference for the multi-table case: a binder index
into the FROM list (which table) and a column position within that table's
schema. The binder index prevents ambiguity and handles self-joins. -/
structure QualifiedRef (schemas : List Nat) where
  /-- Index into the FROM list. -/
  tableIndex : Fin schemas.length
  /-- Column position within the selected table. -/
  columnIndex : Fin (schemas.get tableIndex)

/-- A SELECT over a list of FROM tables, each with a known width.
An empty list (`schemas = []`) is the no-FROM case.
A singleton list is the one-table case. -/
structure SelectN (Lit : Type*) where
  /-- The widths of the FROM tables, in order. -/
  schemas : List Nat
  projection : List (Expr (QualifiedRef schemas) Lit)
  predicate : Pred (QualifiedRef schemas) Lit

/-! ### Injections between levels -/

variable {Lit : Type*}

/-- Embed a no-FROM query into the general fragment (empty FROM list). -/
def lift0N (q : Select0 Lit) : SelectN Lit where
  schemas := []
  projection := q.projection.map (Expr.mapCol Empty.elim)
  predicate := q.predicate.mapCol Empty.elim

/-- Embed a one-table query into the general fragment (singleton FROM list).
This makes the implicit singleton semantics explicit: the single table
appears at binder index 0 with its width. -/
def lift1N {width : Nat} (q : Select1 width Lit) : SelectN Lit where
  schemas := [width]
  projection := q.projection.map (Expr.mapCol fun col => ⟨⟨0, Nat.zero_lt_one⟩, col⟩)
  predicate := q.predicate.mapCol fun col => ⟨⟨0, Nat.zero_lt_one⟩, col⟩

/-- Embed a no-FROM query into the one-table case.

The resulting `Select1` ignores all columns: its expressions and predicates
use only literals (every column reference is vacuously eliminated from
`Empty`). Consequently the predicate evaluates identically on every input
row. If the predicate keeps, **every row of the input table produces one
output row** with the same constant projection; if the predicate discards,
the output is empty regardless of the table contents.

This makes the singleton precondition explicit: to recover the original
`Select0` semantics (zero or one output row), the caller must supply
exactly one input row. The type does not enforce this; see
`lift01_rows` in `Thms` for the per-row characterisation. -/
def lift01 {width : Nat} (q : Select0 Lit) : Select1 width Lit where
  projection := q.projection.map (Expr.mapCol Empty.elim)
  predicate := q.predicate.mapCol Empty.elim

/-! ### Three-valued logic -/

/-- Three-valued NOT. -/
def not3 : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

/-- Three-valued AND. -/
def and3 : Option Bool → Option Bool → Option Bool
  | some true, r => r
  | some false, _ => some false
  | none, some false => some false
  | none, _ => none

/-- Three-valued OR. -/
def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | some false, r => r
  | none, some true => some true
  | none, _ => none

/-! ### Semantic evaluation -/

section Eval

variable {Col Lit V : Type*}

/-- Evaluate an expression given a column-lookup function and a literal
interpretation. The literal interpretation maps `Lit` values to the
semantic domain `V`. -/
def Expr.eval (lookupCol : Col → V) (interpLit : Lit → V) : Expr Col Lit → V
  | .col ref => lookupCol ref
  | .lit v => interpLit v

/-- Evaluate a predicate given a column lookup, a literal interpretation,
and a comparison function. Returns `Option Bool` (three-valued). -/
def Pred.eval (lookupCol : Col → V) (interpLit : Lit → V)
    (compare : V → V → Option Bool) : Pred Col Lit → Option Bool
  | .truth v => v
  | .cmp l r => compare (l.eval lookupCol interpLit) (r.eval lookupCol interpLit)
  | .not p => not3 (p.eval lookupCol interpLit compare)
  | .and l r => and3 (l.eval lookupCol interpLit compare) (r.eval lookupCol interpLit compare)
  | .or l r => or3 (l.eval lookupCol interpLit compare) (r.eval lookupCol interpLit compare)

end Eval

section Select0Eval

variable {Lit V : Type*}

/-- Evaluate a Select0 query. The input is one empty row (zero columns).
Returns zero rows (predicate not `some true`) or one row of projected
literal values. The return type `List (List V)` preserves the row-level
structure so that cross-arity evaluator agreement can be stated. -/
def evalSelect0 (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select0 Lit) : List (List V) :=
  let row := q.projection.map fun e => e.eval Empty.elim interpLit
  if q.predicate.eval (Col := Empty) Empty.elim interpLit compare == some true
  then [row] else []

end Select0Eval

section Select1Eval

variable {Id Kind : Type*} {Value : Kind → Type*} {Lit V : Type*}

/-- Look up a column in a Scan.Row by Fin index, via a cell evaluator. -/
def lookupCol1 {schema : Scan.Schema Id Kind} (row : Scan.Row schema Value)
    (evalCell : (k : Kind) → Option (Value k) → V) (col : Fin schema.width) : V :=
  evalCell (schema.kind col).2 (row col)

/-- Evaluate a Select1 predicate on a single row, producing a Scan.Predicate. -/
def select1Predicate {schema : Scan.Schema Id Kind}
    (evalCell : (k : Kind) → Option (Value k) → V)
    (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select1 schema.width Lit) : Scan.Predicate schema Value :=
  fun row => q.predicate.eval (lookupCol1 row evalCell) interpLit compare

/-- Evaluate a Select1 query against a table. Filter rows by the predicate,
then project output expressions. -/
def evalSelect1 {schema : Scan.Schema Id Kind}
    (evalCell : (k : Kind) → Option (Value k) → V)
    (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : Select1 schema.width Lit) (table : Scan.Table schema Value) : List (List V) :=
  let filtered := Scan.select (select1Predicate evalCell interpLit compare q) table
  filtered.map fun row =>
    q.projection.map fun e => e.eval (lookupCol1 row evalCell) interpLit

/-- Evaluate a Select1 query on a flat `List (List V)` table representation.
Each inner `List V` is one row; column lookup uses `List.getD` with `default`.
This evaluator parallels `evalSelectN` on singleton FROM lists and exists so
that the 1→N evaluator agreement can be stated at the same type level.

**Malformed input**: if a row is shorter than the declared `width`, columns
beyond its length read `default`. The caller is responsible for providing rows
of the declared width; well-formed inputs never reach the fallback. -/
def evalSelect1Flat [Inhabited V] {width : Nat} (interpLit : Lit → V)
    (compare : V → V → Option Bool) (q : Select1 width Lit)
    (table : List (List V)) : List (List V) :=
  let filtered := table.filter fun row =>
    q.predicate.eval (fun col => row.getD col.val default) interpLit compare == some true
  filtered.map fun row =>
    q.projection.map fun e => e.eval (fun col => row.getD col.val default) interpLit

end Select1Eval

section SelectNEval

variable {V : Type*}

/-- Cartesian product of a list of tables: given a list of tables (each a
`List α`), produce all ways to pick one element from each table. The empty
product is a single empty selection `[[]]`. -/
def cartesian {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | table :: rest =>
    let restProducts := cartesian rest
    table.flatMap fun row => restProducts.map fun product => row :: product

/-- Look up a column in a product row for the multi-table case. The product
row is `List (List V)` — a list of chosen rows (one per FROM table).
The qualified reference indexes first into the table, then into the column.

**Malformed shape fallback**: returns `default` when the product row has
fewer tables than `schemas.length` or when a table row is shorter than its
declared width. Well-typed `QualifiedRef` indices guarantee the bounds
are in range; the `Inhabited` default is unreachable for inputs where
`productRow.length = schemas.length` and each row's length matches the
corresponding schema width. See `lookupColN_eq_getD` in `Thms` for the
concrete characterisation. -/
def lookupColN [Inhabited V] (productRow : List (List V)) (schemas : List Nat)
    (ref : QualifiedRef schemas) : V :=
  match productRow[ref.tableIndex.val]? with
  | some tableRow =>
    match tableRow[ref.columnIndex.val]? with
    | some v => v
    | none => default
  | none => default

variable {Lit : Type*}

/-- Evaluate a SelectN query against a list of tables (each pre-flattened
to `List (List V)`). The FROM list order matches `schemas`.
The result is a list of output rows (each a `List V`). -/
def evalSelectN [Inhabited V] (interpLit : Lit → V) (compare : V → V → Option Bool)
    (q : SelectN Lit) (tables : List (List (List V))) : List (List V) :=
  let product := cartesian tables
  let filtered := product.filter fun productRow =>
    (q.predicate.eval (lookupColN productRow q.schemas) interpLit compare) == some true
  filtered.map fun productRow =>
    q.projection.map fun e => e.eval (lookupColN productRow q.schemas) interpLit

end SelectNEval

/-! ### Emptiness of `QualifiedRef []` -/

/-- `QualifiedRef []` is empty: the FROM list has no tables, so there are
no valid column references. -/
instance : IsEmpty (QualifiedRef []) :=
  ⟨fun ref => Fin.elim0 ref.tableIndex⟩

/-! ### Lookup agreement helpers -/

section LookupHelpers

variable {Lit V : Type*}

/-- Any two functions from an empty type agree. -/
theorem funext_empty {α : Sort*} (f g : Empty → α) : f = g :=
  funext fun e => Empty.elim e

/-- Any two functions from `QualifiedRef []` agree (the type is empty). -/
theorem funext_qualifiedRef_nil {α : Sort*} (f g : QualifiedRef [] → α) : f = g :=
  funext fun ref => (IsEmpty.false ref).elim

/-- `lookupColN` on a singleton product row `[row]` with schemas `[w]`
agrees with `List.getD` on that row. -/
theorem lookupColN_singleton [Inhabited V] (row : List V) (w : Nat)
    (ref : QualifiedRef [w]) :
    lookupColN [row] [w] ref = row.getD ref.columnIndex.val default := by
  obtain ⟨⟨ti, hti⟩, ⟨ci, hci⟩⟩ := ref
  simp only [List.length_cons, List.length_nil] at hti
  have : ti = 0 := by omega
  subst this
  rfl

end LookupHelpers

/-! ### Commutativity of evaluation with lifts -/

section Commutation

variable {Lit V : Type*}

/-- Mapping `Empty.elim` over an `Expr Empty Lit` is the identity. -/
theorem Expr.mapCol_empty (e : Expr Empty Lit) :
    Expr.mapCol (Col₁ := Empty) (Col₂ := Empty) (Lit := Lit) Empty.elim e = e := by
  cases e with
  | col ref => exact Empty.elim ref
  | lit _ => rfl

/-- Mapping `Empty.elim` over a `Pred Empty Lit` is the identity. -/
theorem Pred.mapCol_empty (p : Pred Empty Lit) :
    Pred.mapCol (Col₁ := Empty) (Col₂ := Empty) (Lit := Lit) Empty.elim p = p := by
  induction p with
  | truth _ => rfl
  | cmp l r => simp [Pred.mapCol, Expr.mapCol_empty]
  | not _ ih => simp [Pred.mapCol, ih]
  | and _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]
  | or _ _ ihl ihr => simp [Pred.mapCol, ihl, ihr]

end Commutation

end Silmaril.Relational.Select
