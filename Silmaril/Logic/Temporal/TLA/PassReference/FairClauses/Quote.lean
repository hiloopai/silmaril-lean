module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs
public import Lean
public meta import Lean

/-! # Quote compiled fairness-clause certificates for the kernel

The counterpart of `Fairness.Quote` for `Safe /\ F₁ /\ … /\ Fₙ`: quote a
`FairClausesInput` and a compiled left-nested chain as closed terms, reusing
the safety and fairness quoters, and the bulleted list `/\ Safe /\ F₁ … /\ Fₙ`
as a compiled conjunction list. Anything outside these shapes is an
elaboration error, not a quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

/-- Quote one resolved clause. -/
def quoteFairClause (clause : FairClause) : Lean.Expr :=
  mkAppN (mkConst ``FairClause.mk) #[quoteFairness clause.kind, toExpr clause.action, toExpr clause.subscript]

/-- Quote a list of resolved clauses. -/
def quoteFairClauseList (clauses : List FairClause) : Lean.Expr :=
  clauses.foldr (fun clause rest => mkApp3 (mkConst ``List.cons [0]) (mkConst ``FairClause)
    (quoteFairClause clause) rest) (mkApp (mkConst ``List.nil [0]) (mkConst ``FairClause))

/-- Quote a resolved fairness-clause input. -/
def quoteFairClausesInput (input : FairClausesInput) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``FairClausesInput.mk) #[← quoteInput input.spec, toExpr input.safe,
    ← quoteSpecInput input.safety, quoteFairClauseList input.clauses]

/-- Quote a compiled left-nested chain of `count` fairness clauses over the
certified form of `Safe`. -/
def quoteFairClausesForm : Nat → DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | 0, safe => quoteForm safe
  | count + 1, .binary op left (.fairness kind p observation) => do
    return node ``DataElab.Temporal.Form.binary #[toExpr op, ← quoteFairClausesForm count left,
      node ``DataElab.Temporal.Form.fairness #[quoteFairness kind, ← quotePredicate p,
        ← quoteObservation observation]]
  | _, _ => throwError "compiled form outside the certified fairness-clause shape"

/-- Quote a compiled conjunction list whose first item is the certified form
of `Safe`, followed by exactly `count` fairness clauses. -/
def quoteFairBulletsForm (count : Nat) : DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | .junction .conjunction (safe :: items) => do
    unless items.length = count do throwError "compiled list has {items.length} clauses, not {count}"
    let clauses : List Lean.Expr ← items.mapM fun item => do
      let .fairness kind p observation := item
        | throwError "compiled list item outside the certified fairness-clause shape"
      return node ``DataElab.Temporal.Form.fairness #[quoteFairness kind, ← quotePredicate p,
        ← quoteObservation observation]
    let safe ← quoteForm safe
    let form := mkApp2 (mkConst ``DataElab.Temporal.Form) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
    let list := (safe :: clauses).foldr (fun item rest => mkApp3 (mkConst ``List.cons [0]) form item rest)
      (mkApp (mkConst ``List.nil [0]) form)
    return node ``DataElab.Temporal.Form.junction #[mkConst ``Surface.Junction.conjunction, list]
  | _ => throwError "compiled form outside the certified bulleted fairness-clause shape"

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
