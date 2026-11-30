module
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Correspondence.Thms
import Silmaril.Proofs.Formats.Sqlite.Sql.Transactions.Lemon.Pinned

namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned

open Silmaril.Formats.Lemon.Table.Runtime (PushTable)

/-- For the pinned transaction table, all inputs yield their exact syntax
result. Accepted inputs return the defined ASTs in source order. Every other
input returns a syntax rejection at this fuel bound and above. -/
public theorem run_eq (tokens : List Token) (more : Nat) :
    run table (fuelBound + more) tokens = syntaxResult (recognize tokens) :=
  Certificate.run_eq Proofs.Formats.Sqlite.Sql.Transactions.Lemon.pinned_check more tokens

/-- Two-way acceptance with the exact defined AST projection. -/
public theorem accepts_iff (tokens : List Token) (more : Nat) (asts : List TransactionStatement) :
    run table (fuelBound + more) tokens = .ok asts ↔ recognize tokens = some asts := by
  rw [run_eq]
  cases recognize tokens <;> simp [syntaxResult]

/-- The full source-derived table inherits the correspondence via comparison
of its bounded one-push reports with the pinned footprint at the finite frontier.
The SQLite regression performs this comparison for both pinned profiles. -/
public theorem source_run_eq (source : PushTable)
    (validated : Certificate.sameFeeds table source.queries frontier = true)
    (tokens : List Token) (more : Nat) :
    run source.queries (fuelBound + more) tokens = syntaxResult (recognize tokens) :=
  Certificate.run_eq (Certificate.check_of_sameFeeds
    Proofs.Formats.Sqlite.Sql.Transactions.Lemon.pinned_check validated) more tokens

end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned
