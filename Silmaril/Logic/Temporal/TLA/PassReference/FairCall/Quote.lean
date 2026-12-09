module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs
public import Lean
public meta import Lean

/-! # Quote compiled fairness certificates with action calls for the kernel

The counterpart of `FairClauses.Quote` for `FairCallsInput`: quote the
resolved input, with its clauses' actions and the module's unary definitions,
as a closed term. Compiled forms are quoted with the `FairClauses` quoters,
which already cover a call's compiled data term. Anything outside these shapes
is an elaboration error, not a quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

deriving instance ToExpr for PassReference.FairAction

/-- Quote one resolved clause. -/
def quoteFairActionClause (clause : FairActionClause) : Lean.Expr :=
  mkAppN (mkConst ``FairActionClause.mk) #[quoteFairness clause.kind, toExpr clause.action,
    toExpr clause.subscript]

/-- Quote a resolved input with action calls. -/
def quoteFairCallsInput (input : FairCallsInput) : TermElabM Lean.Expr := do
  let clauses ← Meta.mkListLit (mkConst ``FairActionClause) (input.clauses.map quoteFairActionClause)
  let entry := fun ((id, home, body) : BindingId × Site × Surface.Expr) => do
    let body ← quoteSurface body
    Meta.mkAppM ``Prod.mk #[toExpr id, ← Meta.mkAppM ``Prod.mk #[toExpr home, body]]
  let type ← Meta.mkAppM ``Prod #[mkConst ``BindingId,
    ← Meta.mkAppM ``Prod #[mkConst ``Site, mkConst ``Surface.Expr]]
  let callees ← Meta.mkListLit type (← input.callees.mapM entry)
  return mkAppN (mkConst ``FairCallsInput.mk) #[← quoteInput input.spec, toExpr input.safe,
    ← quoteSpecInput input.safety, clauses, callees]

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
