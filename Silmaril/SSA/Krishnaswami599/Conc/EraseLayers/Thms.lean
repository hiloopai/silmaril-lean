module

public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.Conc.EraseLayers

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLayers.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- A tree with an `out` does not fault. -/
theorem Machine.not_faults_of_out_eq {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}}
    {W X : Type} [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] [NomSepAlg 𝔸 W]
    [Nominal 𝔸 X] (M : Machine 𝔸 S₀ W) {c c' : Tree S₀.R X} {w : W}
    (h : M.out c w = M.out c' w) (hnf : ¬ M.Faults c w) : ¬ M.Faults c' w :=
  Machine.proof_not_faults_of_out_eq M h hnf

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

/-- **The erasure of `C[r]` depends on `r` through its erasure only.** -/
theorem CCtx9BA.er_plug_congr {K : S.CTy} (C : CCtx9BA T Γ' ξ' l' Γ ξ l K) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : r.er = r'.er) : (C.plug r).er = (C.plug r').er :=
  CCtx9BA.proof_er_plug_congr C h

theorem CtxEqAt.symm {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') : CtxEqAt Sg 𝓔 Ax R L' P' r' r :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, h3⟩ := h hC γ hp hj
    exact ⟨h1.symm, h3, h2⟩

theorem CtxEqAt.trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm9BA T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
  CtxEqAt.proof_trans h h'

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **(R1), for one erasure.**  Two valid regions with the same erasure have the same `out` in
every context of the calculus typed without the rules `eq-effect`, from each state of the
precondition of the context; and neither faults. -/
theorem CCtxDer9BA.out_eq_of_er_eq {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P')
    (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer9BA.proof_out_eq_of_er_eq hE hI hW1 hL hSg hR hR' hv hv' he hC γ hp hj

omit [Nonempty T.Fml] hI hL hSg in
/-- Two regions equal by the contexts of the calculus have erasures with the same `out` in every
typed context, and neither erasure faults. -/
theorem CtxEqAt.out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  CtxEqAt.proof_out_er hE hW1 h hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **(R1), for one erasure, in a context typed with any rules.**  Two valid regions with the same
erasure have the same `out` in every context of the calculus, the rules `eq-effect` allowed in its
other subterms, if the two sides of each axiom are equal at the type when they are valid. -/
theorem CCtxDer9BA.out_eq_of_er_eq_any {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er)
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer9BA.proof_out_eq_of_er_eq_any hE hI hW1 hL hSg hAx hv hv' he hC γ hp hj

/-- **Two valid regions with the same erasure are equal by the contexts of the calculus.** -/
theorem CtxEqAt.of_er_eq {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er) :
    CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  CCtxDer9BA.out_eq_of_er_eq_any hE hI hW1 hL hSg hAx hv hv' he hC γ hp hj

/-- **(T3), for the contexts of the calculus**: the two sides of an equation derived with no law
of threads are equal by the contexts of the calculus, typed with any rules. -/
theorem CDerOn9BA.ctxEqAt_inner {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg false L' r r' P')) : CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ := CCtxDer9BA.out_eq_of_eq_inner hE hI hW1 hL hSg hAx he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

/-- **(T3), for the contexts of the calculus, with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thr`. -/
theorem CDerOn9BA.ctxEqAt_thr {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg true L' r r' P')) : CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ := CCtxDer9BA.out_eq_of_eq_thr hE hI hW1 hL hSg hAx hLaw hDet hU he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

/-- **(R2), down, for an equation derived with no law of threads.**  The equation and the context
may be derived with any rules.  Then the erasures of `C[r]` and of `C[r']` have the same `out`,
divergence included, from each state of the precondition of the context; and neither faults. -/
theorem CCtxDer9BA.out_er_eq_of_eq_inner {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  CCtxDer9BA.proof_out_er_eq_of_eq_inner hE hI hW1 hL hSg hAx he hC γ hp hj

/-- **(R2), down, for an equation derived with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thr`. -/
theorem CCtxDer9BA.out_er_eq_of_eq_thr {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  CCtxDer9BA.proof_out_er_eq_of_eq_thr hE hI hW1 hL hSg hAx hLaw hDet hU he hC γ hp hj

end Layers

end Ref

end SSA
