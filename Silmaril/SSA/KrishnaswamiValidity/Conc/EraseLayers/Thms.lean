module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseLayers.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EraseLayers

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

theorem Graded.CtxEqAt.symm {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r') : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r' r :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, h3⟩ := h hC γ hp hj
    exact ⟨h1.symm, h3, h2⟩

theorem Graded.CtxEqAt.trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm9BA T Γ' ξ' l' .reg}
    (h : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
  Graded.CtxEqAt.proof_trans h h'

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **(R1), for one erasure.**  Two valid regions with the same erasure have the same `out` in
every context of the calculus typed without the rules `eq-effect`, from each state of the
precondition of the context; and neither faults. -/
theorem Graded.CCtxDer.out_eq_of_er_eq (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P')
    (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Graded.CCtxDer.proof_out_eq_of_er_eq hE hI hW1 hL hSg h𝓔 hR hR' hv hv' he hC γ hp hj

omit [Nonempty T.Fml] hI hL hSg in
/-- Two regions equal by the contexts of the calculus have erasures with the same `out` in every
typed context, and neither erasure faults. -/
theorem Graded.CtxEqAt.out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  Graded.CtxEqAt.proof_out_er hE hW1 h hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **(R1), for one erasure, in a context typed with any rules.**  Two valid regions with the same
erasure have the same `out` in every context of the calculus, the rules `eq-effect` allowed in its
other subterms, if the two sides of each axiom are equal at the type when they are valid. -/
theorem Graded.CCtxDer.out_eq_of_er_eq_any (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er)
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Graded.CCtxDer.proof_out_eq_of_er_eq_any hE hI hW1 hL hSg hAx h𝓔 hv hv' he hC γ hp hj

/-- **Two valid regions with the same erasure are equal by the contexts of the calculus.** -/
theorem Graded.CtxEqAt.of_er_eq (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : r.er = r'.er) :
    Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  Graded.CCtxDer.out_eq_of_er_eq_any hE hI hW1 hL hSg hAx h𝓔 hv hv' he hC γ hp hj

/-- **(T3), for the contexts of the calculus**: the two sides of an equation derived with no law
of threads are equal by the contexts of the calculus, typed with any rules. -/
theorem Graded.CDerOn.ctxEqAt_inner (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L' r r' P')) : Graded.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ := Graded.CCtxDer.out_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

/-- **(T3), for the contexts of the calculus, with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thr`. -/
theorem Graded.CDerOn.ctxEqAt_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg true L' r r' P')) : Graded.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2⟩ := Graded.CCtxDer.out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj
    exact ⟨h1, h2, Machine.not_faults_of_out_eq _ h1 h2⟩

/-- **(R2), down, for an equation derived with no law of threads.**  The equation and the context
may be derived with any rules.  Then the erasures of `C[r]` and of `C[r']` have the same `out`,
divergence included, from each state of the precondition of the context; and neither faults. -/
theorem Graded.CCtxDer.out_er_eq_of_eq_inner (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  Graded.CCtxDer.proof_out_er_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 he hC γ hp hj

/-- **(R2), down, for an equation derived with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thr`. -/
theorem Graded.CCtxDer.out_er_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').er.den T (I.cenv ξ γ)))) w :=
  Graded.CCtxDer.proof_out_er_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj

end Layers

end Ref

end SSA
