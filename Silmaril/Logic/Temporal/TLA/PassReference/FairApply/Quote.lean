module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
public import Lean
public meta import Lean

/-! # Quote compiled fairness certificates with first-order calls for the kernel

The counterpart of `FairCall.Quote` for `FairApplyInput`: quote the resolved
input, with its clauses' actions and the module's first-order definitions, as
a closed term. Compiled forms are quoted with the `FairClauses` quoters, which
already cover a call's compiled data term. Anything outside these shapes is an
elaboration error, not a quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

deriving instance ToExpr for PassReference.FairApplyAction

/-- Quote one resolved clause. -/
def quoteFairApplyClause (clause : FairApplyClause) : Lean.Expr :=
  mkAppN (mkConst ``FairApplyClause.mk) #[quoteFairness clause.kind, toExpr clause.action,
    toExpr clause.subscript]

/-- Quote the recorded first-order definitions of a module. -/
def quoteCallees (callees : List (BindingId × Site × Nat × Surface.Expr)) : TermElabM Lean.Expr := do
  let entry := fun ((id, home, arity, body) : BindingId × Site × Nat × Surface.Expr) => do
    let body ← quoteSurface body
    Meta.mkAppM ``Prod.mk #[toExpr id, ← Meta.mkAppM ``Prod.mk #[toExpr home,
      ← Meta.mkAppM ``Prod.mk #[toExpr arity, body]]]
  let type ← Meta.mkAppM ``Prod #[mkConst ``BindingId, ← Meta.mkAppM ``Prod #[mkConst ``Site,
    ← Meta.mkAppM ``Prod #[mkConst ``Nat, mkConst ``Surface.Expr]]]
  Meta.mkListLit type (← callees.mapM entry)

/-- Quote a resolved input with first-order calls. -/
def quoteFairApplyInput (input : FairApplyInput) : TermElabM Lean.Expr := do
  let clauses ← Meta.mkListLit (mkConst ``FairApplyClause) (input.clauses.map quoteFairApplyClause)
  return mkAppN (mkConst ``FairApplyInput.mk) #[← quoteInput input.spec, toExpr input.safe,
    ← quoteSpecInput input.safety, clauses, ← quoteCallees input.callees]

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
