module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.CtxSound

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/CtxSound.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer.sound_aux {R : Bool → CRule → Prop} (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread)
    (E : EqSem T) {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CEqReg E L' r r' P' → (J.eq r r').Holds E :=
  CCtxDer.proof_sound_aux hE hI hW1 hL hSg hV E h

theorem CCtxDer.sound_of {R : Bool → CRule → Prop} (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound_of hE hI hW1 hL hSg hV E he h

theorem CCtxDer.sound (h𝓔 : 𝓔.ActValid) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hR : ∀ b, ¬ R b .eqEffectReg)
    (hR' : ∀ b, ¬ R b .eqEffectLab)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound hE hI hW1 hL hSg h𝓔 hA1 hR hR' E he h

theorem CCtxDer.sound_cDer (h𝓔 : 𝓔.ActValid) (E₀ : EqSem T)
    (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R false .det → E₀.DetSound (EffSem.std hE hI hW1 hL))
    (hU : R false .fixUnif → E₀.Unif) (hUN : R false .fixUnifN → E₀.UnifN) (E : EqSem T)
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn.valid_of_seg hE hI hW1 hL hSg (Vff77e904.SC.EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) E₀
      (hEE := hEE) hA1 (fun _ => hLaw) (fun _ => hK) hDet hU hUN hj).1) E he h

theorem CCtxDer.valid_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hR : ∀ b, ¬ R b .eqEffectReg)
    (hR' : ∀ b, ¬ R b .eqEffectLab) {r : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) : CValidReg L (C.plug r) P :=
  CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound hE hI hW1 hL hSg h𝓔 hA1 hR hR' _ (CEqReg.refl hE hW1 hv) h)

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

theorem CCtxDer.out_eq_of_poolEqAtS (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg)
    (hR' : ∀ b, ¬ R b .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : Designated.SC.PoolEqAt r r' P') {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_poolEqAtS hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv hv' he hC γ hp hj

end Out

end SSA.V029ee33c.Ref
