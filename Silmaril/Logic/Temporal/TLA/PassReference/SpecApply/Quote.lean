module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Lean
public meta import Lean

/-! # Quote compiled safety certificates with direct calls for the kernel

The counterpart of `Spec.Quote` for `SpecApplyInput`: quote the safety input
with the module's first-order definitions as a closed term, and the same for
`SpecCallInput`, whose operands may be calls. Compiled forms are
quoted with `Spec.Quote.quoteForm`, which already covers a call's compiled
data term. Anything outside these shapes is an elaboration error, not a
quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term
open Resolution

/-- Quote a resolved safety input with first-order calls. -/
def quoteSpecApplyInput (input : SpecApplyInput) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``SpecApplyInput.mk) #[← quoteSpecInput input.safety, ← quoteCallees input.callees]

/-- Quote a resolved safety input whose operands may be calls. -/
def quoteSpecCallInput (input : SpecCallInput) : TermElabM Lean.Expr := do
  let entry := fun ((id, home, body) : BindingId × Site × Surface.Expr) => do
    Meta.mkAppM ``Prod.mk #[toExpr id, ← Meta.mkAppM ``Prod.mk #[toExpr home, ← quoteSurface body]]
  let type ← Meta.mkAppM ``Prod #[mkConst ``BindingId,
    ← Meta.mkAppM ``Prod #[mkConst ``Site, mkConst ``Surface.Expr]]
  return mkAppN (mkConst ``SpecCallInput.mk) #[← quoteInput input.spec, toExpr input.init, toExpr input.next,
    toExpr input.subscript, ← Meta.mkListLit type (← input.definitions.mapM entry), ← quoteCallees input.callees]

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
