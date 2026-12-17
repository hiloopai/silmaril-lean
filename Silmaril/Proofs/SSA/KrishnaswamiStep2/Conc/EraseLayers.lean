module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseLayers.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

theorem CCtx.proof_er_plug_congr {K : S.CTy} (C : CCtx T Γ' ξ' l' Γ ξ l K) {r r' : CTm T Γ' ξ' l' .reg}
    (h : r.erased = r'.erased) : (C.plug r).erased = (C.plug r').erased := by
  induction C <;> simp_all [CCtx.plug, Designated.Ref.CTm.erased]

theorem _root_.SSA.Vff77e904.SC.CtxEqAt.proof_trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm T Γ' ξ' l' .reg}
    (h : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : SC.CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    SC.CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, -⟩ := h hC γ hp hj
    obtain ⟨h1', -, h3'⟩ := h' hC γ hp hj
    exact ⟨h1.trans h1', h2, h3'⟩

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer.proof_out_eq_of_er_eq (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : r.erased = r'.erased) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨h1, h2, -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv hC γ hp hj
  obtain ⟨h1', h2', -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv' hC γ hp hj
  rw [CCtx.proof_er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

omit [Nonempty T.Fml] hI hL hSg in
theorem _root_.SSA.Vff77e904.SC.CtxEqAt.proof_out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (h : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2, h2'⟩ := h hC γ hp hj
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.proof_out_eq_of_er_eq_any (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : r.erased = r'.erased)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  have hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread := fun _ hj =>
    CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 hj
  have v : CValidReg L (C.plug r) P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv) hC)
  have v' : CValidReg L (C.plug r') P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv') hC)
  obtain ⟨h1, h2, -⟩ := SC.CValidReg.out_er hE hW1 v γ hp hj
  obtain ⟨h1', h2', -⟩ := SC.CValidReg.out_er hE hW1 v' γ hp hj
  rw [CCtx.proof_er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

theorem CDerOn.proof_ctxEqAt_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ :=
      CCtxDer.out_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

theorem CDerOn.proof_ctxEqAt_thrS (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ :=
      CCtxDer.out_eq_of_eq_thrS hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

theorem CCtxDer.proof_out_er_eq_of_eq_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ :=
    CCtxDer.out_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' he hC γ hp hj
  have h2' := Machine.not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

theorem CCtxDer.proof_out_er_eq_of_eq_thrS (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ :=
    CCtxDer.out_eq_of_eq_thrS hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC γ hp hj
  have h2' := Machine.not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

end Layers

end Ref

end SSA.Vff77e904
