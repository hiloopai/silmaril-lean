module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

open Ref

theorem entails_of_eq {P Q : Assn I Γ} (h : P = Q) : P.Entails Q := fun _ _ hw => h ▸ hw

theorem entails_refl (P : Assn I Γ) : P.Entails P := fun _ _ hw => hw

theorem Entails.trans' {P Q R : Assn I Γ} (h : P.Entails Q) (h' : Q.Entails R) : P.Entails R :=
  fun γ _ hw => h' γ (h γ hw)

theorem star_mono {P P' Q Q' : Assn I Γ} (h : P.Entails P') (h' : Q.Entails Q') :
    (P.star Q).Entails (P'.star Q') :=
  fun γ _ ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ hp, h' γ hq, hj⟩

theorem star_comm (P Q : Assn I Γ) : P.star Q = Q.star P :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩,
      fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩⟩

instance : _root_.Std.Commutative (Assn.star (I := I) (Γ := Γ)) := ⟨star_comm⟩

end Laws

end Ref

end SSA.Designated
