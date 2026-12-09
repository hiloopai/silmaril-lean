module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Defs
public import Lean
public meta import Lean

/-! # Quote one certified specification with call operands and fairness for the kernel

The counterpart of `SpecApply.Quote` for `SpecCallFairInput`: the safety part
is quoted by `quoteSpecCallInput` and each clause by `quoteFairApplyClause`.
A compiled infix chain is quoted with `FairClauses.Quote.quoteFairClausesForm`,
whose base is the safety form `Spec.Quote.quoteForm` quotes; a compiled
bulleted list, whose first two items are the state conjunct and the box, with
`quoteSpecCallFairBulletsForm`. Anything outside these shapes is an
elaboration error, not a quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open DataElab hiding Diagnostic DiagnosticKind Unsupported

/-- Quote a resolved specification with call operands and fairness clauses. -/
def quoteSpecCallFairInput (input : SpecCallFairInput) : TermElabM Lean.Expr := do
  let clauses ← Meta.mkListLit (mkConst ``FairApplyClause) (input.clauses.map quoteFairApplyClause)
  return mkAppN (mkConst ``SpecCallFairInput.mk) #[← quoteSpecCallInput input.safety, clauses]

/-- Quote a compiled conjunction list `[Init, [][Next]_e, F₁, …]` with exactly
`count` fairness clauses after the box. -/
def quoteSpecCallFairBulletsForm (count : Nat) : DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | .junction .conjunction (.state p :: .alwaysBracket q observation :: items) => do
    unless items.length = count do throwError "compiled list has {items.length} clauses, not {count}"
    let clauses : List Lean.Expr ← items.mapM fun item => do
      let .fairness kind a fairObservation := item
        | throwError "compiled list item outside the certified fairness-clause shape"
      return node ``DataElab.Temporal.Form.fairness #[quoteFairness kind, ← quotePredicate a,
        ← quoteObservation fairObservation]
    let init := node ``DataElab.Temporal.Form.state #[← quotePredicate p]
    let box := node ``DataElab.Temporal.Form.alwaysBracket #[← quotePredicate q, ← quoteObservation observation]
    let form := mkApp2 (mkConst ``DataElab.Temporal.Form) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
    let list := (init :: box :: clauses).foldr (fun item rest => mkApp3 (mkConst ``List.cons [0]) form item rest)
      (mkApp (mkConst ``List.nil [0]) form)
    return node ``DataElab.Temporal.Form.junction #[mkConst ``Surface.Junction.conjunction, list]
  | _ => throwError "compiled form outside the certified bulleted shape"

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
