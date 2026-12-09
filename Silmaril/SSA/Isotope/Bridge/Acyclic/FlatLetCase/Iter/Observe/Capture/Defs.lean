module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # Closed classification certificates

`ClassCert pe D` bundles a closed flat graph with every hypothesis of
#8186's end-to-end converse:
- forwarding form (`SilentFwd`) and a spin choice (`hspin`);
- enumeration row parameters;
- one-request visible rows;
- an entry jumping to a visible row with a fixed value.

For an open graph with read-only captures, a certificate is required only
after a capture valuation is substituted. That is where capture-dependent
routing is resolved.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal choiceModel mrun)

variable (α Φ : Type) [HasTy Φ (Ty α)] {ε : Type} [HasEff Φ ε]

/-- **A closed classification certificate.** -/
structure ClassCert (pe : ε) {exits : Nat} (D : Fin exits → Ty α) where
  rows : Nat
  g : FiniteCFG Φ rows exits 0
  R : Fin rows → Ty α
  w : Witness g BoundCtx.nil R D
  silent : Fin rows → Bool
  spin : Fin rows
  fwd : SilentFwd g R silent
  hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true
  enum : ∀ j, IsEnum (R j)
  visible : ∀ j, silent j = false → oneRequestBlock (g.block j) = true
  entryRow : Fin (rows + exits)
  entryArg : LetCase.LocallyNameless.Tm Empty Φ 0
  hentry : g.entry = .br entryRow entryArg
  hi : entryRow.val < rows
  hv : silent ⟨entryRow.val, hi⟩ = false
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil entryArg (R ⟨entryRow.val, hi⟩)
  val : CVal α Φ (R ⟨entryRow.val, hi⟩)
  ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure val

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
