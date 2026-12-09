module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheoryCompleteness.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPacking

/-! # Open primitive theories against all lawful models

Scope: an arbitrary open primitive theory `R'` over the names of a free
context `Γ`, any bound context. It is encoded by packing its typed instances
(`PackedInstance Γ R'`), closing under substitution (`SubstClosure`), and
pulling back to `Γ` (`openTheory`).

The semantic packing comparison: in every lawful model, each projection path
of the canonical packing denotes the read of the environment it encodes,
through the iterated product comparisons of the model. So `pack Γ a` denotes
the packed environment map followed by `a` (`denote_substAll_along`).

- `packed_modelValid_of_refinement` (**soundness**, any `Γ`): refinement over
  the pullback of the packed closure holds in every lawful model of `R'`
  itself. A model of `R'` satisfies the packed instances, hence their closure
  (`closure_valid`), hence the pullback.
- `modelValid_packed_iff`: over a name-resolved `Γ`, the models of the packed
  instances are exactly the models of `R'`. The converse direction unpacks
  through the open round trip, which is sound in every model.
- **`packed_refinement_iff_modelValid`**: over a name-resolved `Γ`,
  `Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A ↔
  OpenTheoryModelValid pe Γ R' β a b A`. The right side quantifies over models
  of the original open theory `R'`. The left side is the saturated relation.
  Refinement over `R'` itself is contained in it (`refinement_packed`), but
  equality with it is not claimed.

Not covered: erasing unused slots (`NameResolved` is required of every slot,
and soundness holds without it), and Elgot conservativity.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Refinement Tm TypedRelation)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν] {R' : TypedRelation ν Φ τ}

/-- **Soundness**: refinement over the pullback of the packed closure of an open
theory holds in every lawful model of that theory. -/
theorem packed_modelValid_of_refinement {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ}
    (h : Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A) :
    OpenTheoryModelValid pe Γ R' β a b A :=
  OpenPackingProofs.modelValid_of_refinement pe h

/-- Over a name-resolved context, the lawful models of the packed instances are
exactly the lawful models of the open theory. -/
theorem modelValid_packed_iff {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} :
    OpenModelValid pe (PackedInstance Γ R') Γ β a b A ↔ OpenTheoryModelValid pe Γ R' β a b A :=
  OpenPackingProofs.modelValid_packed_iff pe hΓ

/-- **Open LetCase refinement over an arbitrary open primitive theory is sound and
complete for the lawful models of that theory**, relative to its packed
substitution closure, over a name-resolved free context. -/
theorem packed_refinement_iff_modelValid {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat}
    {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe (PackedInstance Γ R')) Γ) β a b A ↔
      OpenTheoryModelValid pe Γ R' β a b A :=
  OpenPackingProofs.refinement_iff_modelValid pe hΓ ha hb

end Silmaril.Isotope.LetCase.Syntactic
