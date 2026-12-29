module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.Profile.Defs
public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Defs

/-!
# Concrete Shell-to-SelectWhere high-level profiles

This bridge uses the existing SQLite shell parser surface (`Shell.parse?`) and
connects a no-order/no-limit SELECT slice over `sample(id, amount)` to the
independent `SelectWhere.Select1` relational AST/spec.

Unsupported profile inputs are represented by narrow parsers returning `none`.
That is distinct from malformed SQL rejected by a concrete `ParserSig`, invalid
statements admitted by a future wider parser, and runtime SQL errors from a VM or
backend.  The bridge is intentionally conditional on stable parsing: adding
reserved keywords, identifier rules or grammar branches is not assumed monotone.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter.Profile

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational (SqlValue Text)
open Silmaril.SQLite.Relational.SelectWhere
open Silmaril.SQLite.Relational.Compiler
open Silmaril.SQLite.Relational.Compiler.Profile

abbrev colId : Fin 2 := ⟨0, by decide⟩
abbrev colAmount : Fin 2 := ⟨1, by decide⟩

/-- The wider no-order/no-limit shell slice: `SELECT * FROM sample` and
`SELECT * FROM sample WHERE id = <int>`, with the canonical two-column result.
ORDER BY, LIMIT/OFFSET and alternate projections are outside this profile rather
than parse errors at this abstract layer. -/
def scanFilterParser : NarrowParserSig String Shell.Query where
  parse? text :=
    match Shell.parse? text with
    | some query =>
      match query.columns, query.limit, query.offset, query.descending with
      | [.id, .amount], none, 0, false => some query
      | _, _, _, _ => none
    | none => none

/-- Translate the supported shell query slice to the reusable SelectWhere AST. -/
def shellQuerySelect1? (query : Shell.Query) : Option (Select1 2) :=
  match query.columns, query.limit, query.offset, query.descending with
  | [.id, .amount], none, 0, false =>
      let predicate := match query.key with
        | none => Expr.lit (.integer (Int64.ofInt 1))
        | some key => Expr.eq (Expr.col colId) (Expr.lit (.integer key))
      some {
        labels := ["id", "amount"],
        projection := [Expr.col colId, Expr.col colAmount],
        predicate := predicate
      }
  | _, _, _, _ => none

/-- Bridge-domain failures, separate from profile unsupportedness (`parse? = none`)
and from SelectWhere's semantic `EvalError`s.  VM/runtime SQL errors remain in
`shellInterpreter`; this bridge only relates successfully decoded table rows to
the independent relational AST/spec. -/
inductive BridgeFailure where
  | unsupportedQuery
  | malformedRow
  deriving DecidableEq, Repr

/-- Convert the concrete VDBE table rows used by the shell profile into the
relational evaluator's SQL values.  The SelectWhere answer is bag-valued, so no
row-order theorem is claimed here.  Malformed VM row shapes reject the bridge
rather than being exposed as successful SQLite rows. -/
def shellTableRows (table : Vdbe.Table) : Except BridgeFailure (List (List SqlValue)) :=
  table.entries.mapM fun entry =>
    match entry.2 with
    | [.integer id, .integer amount] => .ok [.integer id, .integer amount]
    | _ => .error .malformedRow

/-- Independent SelectWhere semantics for the supported shell slice.  Query
forms outside the slice are a bridge-domain failure, not a concrete parser error
and not a successful SQL answer. -/
def selectWhereResult (table : Vdbe.Table) (query : Shell.Query) : Except BridgeFailure Result := do
  let ast ← match shellQuerySelect1? query with
    | some ast => .ok ast
    | none => .error .unsupportedQuery
  let rows ← shellTableRows table
  .ok (evalSelect1 checkedReferenceProfile ast rows)

/-- Optional success/failure view of the bridge, convenient for graph relations. -/
def selectWhereResult? (table : Vdbe.Table) (query : Shell.Query) : Option Result :=
  match selectWhereResult table query with
  | .ok result => some result
  | .error _ => none

/-- Successful SelectWhere answers as a relation over shell ASTs.  Defined
`EvalError`s are runtime/semantic errors and are not included in this success
relation. -/
def selectWhereSuccess : Silmaril.Relational.QueryRel Vdbe.Table Shell.Query Answer :=
  fun table query answer => selectWhereResult table query = .ok (.ok answer)

/-- The scan-only profile reuses the existing parser from the compiler adapter
and interprets accepted queries with the SelectWhere relational spec. -/
def scanProfile : HighLevelImpl String Shell.Query Vdbe.Table Answer where
  parser := Adapter.scanOnlyParser
  semantics := selectWhereSuccess

/-- The scan+filter profile adds `WHERE id = <int>` while preserving the AST and
meaning of scan-only inputs. -/
def scanFilterProfile : HighLevelImpl String Shell.Query Vdbe.Table Answer where
  parser := scanFilterParser
  semantics := selectWhereSuccess

/-- Observe a concrete shell result as the bag-valued SelectWhere answer used by
this bridge. -/
def shellResultAnswer (result : Shell.Result) : Answer :=
  Answer.ofRows result.columns (result.rows.map fun row => row.map (fun cell => .integer (Int64.ofInt cell)))

end Silmaril.Machine.SQLite.Compiler.Adapter.Profile
