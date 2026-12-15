module

public import Silmaril.SSA.Krishnaswami.Lab.Sound.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lab.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- Soundness of the value theory: equal values denote the same map. -/
theorem sound_val {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    I.interpP v = I.interpP v' :=
  proof_sound_val I h

/-- A pure label term or region denotes a pure computation. -/
theorem interpL_pure {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u : LTm S Γ L P} (h : u.Pure) :
    I.IsPureSem P (I.interpL u) :=
  proof_interpL_pure I h

/-- Soundness of λ_lab: equal label terms and equal regions have equal denotations. -/
theorem sound_lab {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    I.interpL u = I.interpL u' :=
  proof_sound_lab I h

end Interp

end SSA
