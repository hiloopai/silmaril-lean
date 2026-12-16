module

public import Silmaril.SSA.KrishnaswamiRevised.Std.Assn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {Γ : Ctx S}

open Ref

theorem entails_of_eqD16 {P Q : AssnD16 I Γ} (h : P = Q) : P.Entails Q := fun _ _ hw => h ▸ hw

theorem entails_reflD16 (P : AssnD16 I Γ) : P.Entails P := fun _ _ hw => hw

theorem Entails.trans'D16 {P Q R : AssnD16 I Γ} (h : P.Entails Q) (h' : Q.Entails R) : P.Entails R :=
  fun γ _ hw => h' γ (h γ hw)

theorem star_monoD16 {P P' Q Q' : AssnD16 I Γ} (h : P.Entails P') (h' : Q.Entails Q') :
    (P.star Q).Entails (P'.star Q') :=
  fun γ _ ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ hp, h' γ hq, hj⟩

theorem star_commD16 (P Q : AssnD16 I Γ) : P.star Q = Q.star P :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩,
      fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩⟩

instance : _root_.Std.Commutative (AssnD16.star (I := I) (Γ := Γ)) := ⟨star_commD16⟩

end Laws

end Std

end SSA
