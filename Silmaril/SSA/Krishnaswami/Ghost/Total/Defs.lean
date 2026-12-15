module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Inhales that do not block (lab-assertions-theory.md 5.2 (c))

* `Nom.exists_exchange`: a finite set of names can be exchanged with a set of new names.
* `NomSepAlg.W2`: (W2) of theory 0.5.
* `inhaleSet_nonempty`: under (W2), the step of an inhale is not empty when some member of the
  family is compatible with the state.
* `Machine.total_bind_at`: runs that neither diverge nor block compose, at one state.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

/-- (W2) If `p` is compatible with `w`, and `π` exchanges a finite set of names with a set of
names that avoids `p` and `w` and is the identity elsewhere, then `π • p` is compatible with
`w`. -/
def NomSepAlg.W2 (𝔸 : Type*) (W : Type*) [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] : Prop :=
  ∀ (p w : W) (π : FinPerm 𝔸) (C C' : Finset 𝔸), (∃ wp, SepAlg.Join w p wp) →
    Disjoint C' (supp (𝔸 := 𝔸) p ∪ supp w) → (∀ a ∈ C, π a ∈ C') → (∀ a ∈ C', π a ∈ C) →
    (∀ a, a ∉ C → a ∉ C' → π a = a) → ∃ wp, SepAlg.Join w (π • p) wp

end SSA
