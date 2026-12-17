module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.ErasePool.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.EraseSound

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EraseSound.lean` at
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, Designated.ETm 𝒩 Γ L .reg →
    Designated.ETm 𝒩 Γ L .reg → Prop}

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer.out_eq_of_er_eeqv (h𝓔 : 𝓔.ActValid) (hAxE : AxLab AxE) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : Designated.EEqv AxE r.erased r'.erased)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv hE hI hW1 hL hSg h𝓔 hAxE hA1 hR hR' hv hv' he hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.out_eq_of_er_eeqv_any (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : Designated.EEqv AxE r.erased r'.erased) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hA1 hEE hv hv' he hC γ hp hj

theorem _root_.SSA.V029ee33c.SC.CtxEqAt.of_er_eeqv (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : Designated.EEqv AxE r.erased r'.erased) :
    V029ee33c.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  CCtxDer.out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE (hEE := hEE) hA1 hv hv' he hC γ hp hj

end Layers

end SSA.V029ee33c.Ref
