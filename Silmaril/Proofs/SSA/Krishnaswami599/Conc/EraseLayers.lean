module

public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLayers.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

theorem Machine.proof_not_faults_of_out_eq {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}}
    {W X : Type} [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] [NomSepAlg 𝔸 W]
    [Nominal 𝔸 X] (M : Machine 𝔸 S₀ W) {c c' : Tree S₀.R X} {w : W}
    (h : M.out c w = M.out c' w) (hnf : ¬ M.Faults c w) : ¬ M.Faults c' w := by
  intro hf
  have e1 : M.out c w ≠ none := by
    unfold Machine.out
    simp [hnf]
  have e2 : M.out c' w = none := by
    unfold Machine.out
    simp [hf]
  exact e1 (h.trans e2)

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

theorem CCtx9BA.proof_er_plug_congr {K : S.CTy} (C : CCtx9BA T Γ' ξ' l' Γ ξ l K) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : r.er = r'.er) : (C.plug r).er = (C.plug r').er := by
  induction C <;> simp_all [CCtx9BA.plug, CTm9BA.er]

theorem CtxEqAt.proof_trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm9BA T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, -⟩ := h hC γ hp hj
    obtain ⟨h1', -, h3'⟩ := h' hC γ hp hj
    exact ⟨h1.trans h1', h2, h3'⟩

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer9BA.proof_out_eq_of_er_eq {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P')
    (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨h1, h2, -⟩ := CCtxDer9BA.out_er_plug hE hI hW1 hL hSg hR hR' hv hC γ hp hj
  obtain ⟨h1', h2', -⟩ := CCtxDer9BA.out_er_plug hE hI hW1 hL hSg hR hR' hv' hC γ hp hj
  rw [CCtx9BA.proof_er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

omit [Nonempty T.Fml] hI hL hSg in
theorem CtxEqAt.proof_out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2, h2'⟩ := h hC γ hp hj
  obtain ⟨e1, f1⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

theorem CCtxDer9BA.proof_out_eq_of_er_eq_any {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er)
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  have hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe := fun _ hj =>
    CDerOn9BA.safe_any hE hI hW1 hL hSg hAx hj
  have v : CValidReg9BA L (C.plug r) P := CEqReg9BA.left (E := EqSemD16.ofSafe T hE hW1)
    (CCtxDer9BA.sound_of hE hI hW1 hL hSg hV _ (CEqReg9BA.refl hE hW1 hv) hC)
  have v' : CValidReg9BA L (C.plug r') P := CEqReg9BA.left (E := EqSemD16.ofSafe T hE hW1)
    (CCtxDer9BA.sound_of hE hI hW1 hL hSg hV _ (CEqReg9BA.refl hE hW1 hv') hC)
  obtain ⟨h1, h2, -⟩ := CValidReg9BA.out_er hE hW1 v γ hp hj
  obtain ⟨h1', h2', -⟩ := CValidReg9BA.out_er hE hW1 v' γ hp hj
  rw [CCtx9BA.proof_er_plug_congr C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

theorem CCtxDer9BA.proof_out_er_eq_of_eq_inner {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ := CCtxDer9BA.out_eq_of_eq_inner hE hI hW1 hL hSg hAx he hC γ hp hj
  have h2' := Machine.proof_not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

theorem CCtxDer9BA.proof_out_er_eq_of_eq_thr {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w := by
  obtain ⟨h1, h2⟩ := CCtxDer9BA.out_eq_of_eq_thr hE hI hW1 hL hSg hAx hLaw hDet hU he hC γ hp hj
  have h2' := Machine.proof_not_faults_of_out_eq _ h1 h2
  obtain ⟨e1, f1⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r) γ h2
  obtain ⟨e2, f2⟩ := CTm9BA.out_er_of_not_faults hE hW1 (C.plug r') γ h2'
  exact ⟨e1.symm.trans (h1.trans e2), f1, f2⟩

end Layers

end Ref

end SSA
