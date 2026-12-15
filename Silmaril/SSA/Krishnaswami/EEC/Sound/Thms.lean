module

public import Silmaril.SSA.Krishnaswami.EEC.Sound.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc


namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

variable {I} {U : Side S}

/-- Soundness for values (proofs.md §8.7). -/
theorem sound_val (hU : I.Validates U) : {Γ : Ctx S} → {A : VTy S.Base} → {v v' : Val S Γ A} →
    VEq U v v' → I.interpV v = I.interpV v' :=
  @proof_sound_val V _ _ _ S M I U hU
/-- Soundness for computations (proofs.md §8.7). -/
theorem sound_cmp (hU : I.Validates U) : {Γ : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} →
    {t t' : Cmp S Γ Δ P} → CEq U t t' → I.interpC t = I.interpC t' :=
  @proof_sound_cmp V _ _ _ S M I U hU

/-- Without the uniformity rules, EEC† is sound in every Elgot model. -/
theorem validates_none (I : Interp S M) : I.Validates Side.none where
  ret _ h := h.elim
  lab _ h := h.elim

theorem sound_cmp_none {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P}
    (h : CEq Side.none t t') : I.interpC t = I.interpC t' :=
  sound_cmp I.validates_none h

end Interp

end EEC

end SSA
