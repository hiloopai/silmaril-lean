module

public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Iter.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: soundness (proofs.md §3.4)

If `Γ ⊢ a ≈ a' : A` then `⟦a⟧ = ⟦a'⟧`, in every indexed Elgot Freyd category and every
interpretation.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- Theorem 3.4: soundness of the equational theory of λ_iter. -/
theorem sound {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : a ≈ a') :
    I.interp a = I.interp a' :=
  proof_sound I h

end Interp

end SSA
