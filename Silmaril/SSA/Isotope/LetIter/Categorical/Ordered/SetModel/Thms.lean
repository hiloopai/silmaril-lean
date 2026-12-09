module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.SetModel

/-! # Kleisli `SetM` is an ordered model with a strict refinement

- `setLaws`: Kleisli `SetM`, ordered by pointwise inclusion of result sets,
  satisfies `Ordered.Laws`. Iteration is the least fixed point
  `Elgot.Nondet.Runs`, so `iterate` monotonicity is proved by induction on runs.
  These are model facts; they do not follow from the bare hom order.
- `flipRel_sound`: the primitive refinement `inl () ⊑ flip ()` is sound in the
  coin model.
- `flip_not_le`: the converse fails, so the order is not discrete and the
  refinement is strict.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel

open CategoryTheory
open LetIter.LocallyNameless

theorem setLaws : Laws KS := setLaws_proof

theorem coinCoherent : TypingCoherent (ν := Empty) JS MS Coin := coh_proof

theorem flipRel_sound {n : Nat} {β : BoundCtx (Ty Empty) n} {a b : Tm Empty Coin n} {A : Ty Empty}
    (h : flipRel β a b A)
    (da : Derivation Coin (Ctx.nil : Ctx Empty (Ty Empty)) β a A)
    (db : Derivation Coin (Ctx.nil : Ctx Empty (Ty Empty)) β b A) :
    denote JS MS da ≤ denote JS MS db :=
  flipRel_sound_proof h da db

theorem flip_not_le
    (da : Derivation Coin (Ctx.nil : Ctx Empty (Ty Empty)) .nil (.inl .unit)
      (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit))
    (db : Derivation Coin (Ctx.nil : Ctx Empty (Ty Empty)) .nil (.op .flip .unit)
      (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit)) :
    ¬ denote JS MS db ≤ denote JS MS da :=
  flip_not_le_proof da db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel
