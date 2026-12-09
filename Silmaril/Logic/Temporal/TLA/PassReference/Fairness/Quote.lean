module

public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs
public import Lean
public meta import Lean

/-! # Quote compiled fairness certificates for the kernel

The fairness counterpart of `Spec.Quote`: quote a `FairInput` and a compiled
`Safe /\ WF_e(A)` or `Safe /\ SF_e(A)` as closed terms, reusing the safety
quoters for parsed bodies, predicates, observations and the `Safe` form.
Anything outside that shape is an elaboration error, not a quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

def quoteFairness : Surface.Fairness → Lean.Expr
  | .weak => surface `Fairness.weak #[]
  | .strong => surface `Fairness.strong #[]

/-- Quote a fairness certificate's resolved input. -/
def quoteFairInput (input : FairInput) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``FairInput.mk) #[← quoteInput input.spec, toExpr input.safe,
    ← quoteSpecInput input.safety, quoteFairness input.kind, toExpr input.action, toExpr input.subscript]

/-- Quote a compiled `Safe /\ WF_e(A)` or `Safe /\ SF_e(A)`. -/
def quoteFairForm : DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | .binary op safe (.fairness kind p observation) => do
    return node ``DataElab.Temporal.Form.binary #[toExpr op, ← quoteForm safe,
      node ``DataElab.Temporal.Form.fairness #[quoteFairness kind, ← quotePredicate p,
        ← quoteObservation observation]]
  | _ => throwError "compiled form outside the certified fairness shape"

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
