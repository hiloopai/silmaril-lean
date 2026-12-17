module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffects.Frame.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Invariance

/-! The total safety argument adapts Neel Krishnaswami's scTot_roInv.
Run effects propagate by the frame rule and the unchanged exit tags. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- A first-segment test suffices for total invariance. The invariant
may inspect locksets. The effect clause needs no read-only promise. -/
theorem total_invariant (hw : NomSepAlg.W1 A W)
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}
    (ends : Restores r ((P.and F').star F)) (h : Reserved.Reg .tot L r P δ) (φ : Fx) :
    Reserved.Reg .tot (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  Proofs.total_invariant hw ends h φ

end SSA.RunEffects.Judgment
