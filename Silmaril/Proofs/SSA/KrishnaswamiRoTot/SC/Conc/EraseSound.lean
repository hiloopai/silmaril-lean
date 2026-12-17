module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.ErasePool.Thms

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

theorem CCtxDer.proof_out_eq_of_er_eeqv (h𝓔 : 𝓔.ActValid) (hAxE : AxLab AxE) {R : Bool → CRule → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : Designated.EEqv AxE r.erased r'.erased)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨h1, h2, -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv hC γ hp hj
  obtain ⟨h1', h2', -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv' hC γ hp hj
  rw [Vff77e904.Ref.CCtx.er_plug_den_eq hAxE C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.proof_out_eq_of_er_eeqv_any (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRule → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : Designated.EEqv AxE r.erased r'.erased) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  have hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread := fun _ hj =>
    CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx (hEE := hEE) hA1 hj
  have v : CValidReg L (C.plug r) P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv) hC)
  have v' : CValidReg L (C.plug r') P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv') hC)
  obtain ⟨h1, h2, -⟩ := Vff77e904.SC.CValidReg.out_er hE hW1 v γ hp hj
  obtain ⟨h1', h2', -⟩ := Vff77e904.SC.CValidReg.out_er hE hW1 v' γ hp hj
  rw [Vff77e904.Ref.CCtx.er_plug_den_eq hAxE C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

end Layers

end SSA.V029ee33c.Ref
