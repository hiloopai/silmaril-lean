module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open

/-! # Completeness with compound input slots

`pair_iff` compares two source terms over a context whose slots may have any
type, given an `OpenPair` witness: compound slots chosen by the witness are
exchanged to the newest position and opened at every shape, in any order and
any number, until both terms are `ShapeSrc` witnesses. A slot of a type
without shapes needs no further witness.

The proof (`ShapeTreeProofs.reflect`) transports runs, not validity: validity
gives equal runs in every admissible choice model at every environment
(`mrun_of_validAt`); at a separated environment of an opened context, the
run of an opened term is the run of the original at the environment read
back through the shape and the exchange (`mrun_open_pull`,
`mrun_rename_pull`). The opened slot holds the shape's value, built from the
shape's fresh atoms, which are distinct codes; the compound slot itself is
never given codes of its own (separation constrains atom slots only). At the
base, both terms compile to shape trees, compared by `ShapeTreeProofs.main`
under the root closure. Shape extensionality (`shape_ext_at`) reassembles
each opening, and the inverse exchange puts the slot back. The other
direction is repaired soundness at the original context.

Restrictions: the witnesses must open the same slots in the same order for
both terms (the opened pairs are compared); at the base, both terms are
`ShapeSrc` witnesses, so their remaining compound slots may only be passed
on whole.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Completeness with compound input slots.** -/
theorem pair_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (h : OpenPair pe Δ C t u) (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ShapeTreeProofs.pair_iff hps h e₁ e₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
