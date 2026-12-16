module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EraseLayers.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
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

theorem _root_.SSA.Specified.SC.CtxEqAt.proof_trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm T Γ' ξ' l' .reg}
    (h : Specified.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : Specified.SC.CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    Specified.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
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
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : r.er = r'.er) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨h1, h2, -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hR hR' hv hC γ hp hj
  obtain ⟨h1', h2', -⟩ := CCtxDer.out_er_plug hE hI hW1 hL hSg h𝓔 hR hR' hv' hC γ hp hj
  rw [CCtx.er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

omit [Nonempty T.Fml] hI hL hSg in
theorem _root_.SSA.Specified.SC.CtxEqAt.proof_out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (h : Specified.SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2, h2'⟩ := h hC γ hp hj
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.proof_out_eq_of_er_eq_any (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : r.er = r'.er)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  have hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.Safe := fun _ hj =>
    CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hj
  have v : CValidReg L (C.plug r) P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv) hC)
  have v' : CValidReg L (C.plug r') P := CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ (CEqReg.refl hE hW1 hv') hC)
  obtain ⟨h1, h2, -⟩ := CValidReg.out_er hE hW1 v γ hp hj
  obtain ⟨h1', h2', -⟩ := CValidReg.out_er hE hW1 v' γ hp hj
  rw [CCtx.er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

theorem CCtxDer.proof_out_er_eq_of_eq_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ := CCtxDer.out_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 he hC γ hp hj
  have h2' := Machine.not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

theorem CCtxDer.proof_out_er_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ := CCtxDer.out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj
  have h2' := Machine.not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

end Layers

end Ref

end SSA.Specified
