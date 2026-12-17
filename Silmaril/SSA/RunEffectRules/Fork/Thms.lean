module

public import Silmaril.SSA.RunEffectRules.Fork.Defs
public import Silmaril.SSA.RunEffects.Structural.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Fork

/-! Silmaril lift of Neel Krishnaswami's NbR.fork to the syntax of §7.9.
The partition and handle calculations adapt his SC/Conc/ThreadRuns. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

variable {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
  {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
  {δc δ φ : Fx}

/-- The child gives the promised formula at return. Its logical obligation
post may be arbitrary, so this also covers a ranked fork. -/
theorem fork {U : CAssn T (.unit :: Γ)} (stop : StopsNb T)
    (prec : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (deposit : ∀ γ q, q ∈ U.sat γ → q.1 ∈ T.sem (Q.at γ.1))
    (child : Reserved.Reg .part (.arr .unit U φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (parent : Reserved.CEffReg L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    Reserved.CEffReg L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  Proofs.fork he hi hw hl stop prec deposit child parent

end SSA.RunEffects.Judgment
