module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtx.lean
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

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem Graded.CCtxDer.teqAt_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, Graded.CDerOn Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm9BA T Γ' ξ' l' .reg} (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt9BA L (C.plug r) (C.plug r') P :=
  (ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).1
    (Graded.CCtxDer.sound_of hE hI hW1 hL hSg hV _ ((ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).2 he) hC)

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem Graded.CCtxDer.teqAt_plug_noEqEffect (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (he : TEqAt9BA L' r r' P')
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  Graded.CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (Graded.CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **A context typed with any rules keeps equality at a type**, if the two sides of each axiom
are equal at the type when they are valid.  The subterms without the hole may be typed with the
rules `eq-effect`, `det` and `fix-unif`: equality at a type satisfies the laws that are not laws of
threads (`sat_ofTEq_inner`), keeps the predicates of effects (`keepsEff_ofTEq`), has what `det`
asks (`EqSem.ofTEq_detSound`) and has uniformity (`EqSem.ofTEq_unif`). -/
theorem Graded.CCtxDer.teqAt_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt9BA L (C.plug r) (C.plug r') P :=
  Graded.CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => Graded.CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hj) he hC

end Ctx

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Two regions equal at a type have the same exits in every typed context** whose subterms
without the hole are valid: from each state of the precondition of the context, the scheduler has
the same outcomes of the runs that exit on `C[r]` and `C[r']`, and no run of either faults. -/
theorem Graded.CCtxDer.exits_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, Graded.CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (Graded.CCtxDer.teqAt_of hE hI hW1 hL hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **Two regions equal at a type have the same `out` in every typed context** whose subterms
without the hole are valid, divergence included; and it is not a fault. -/
theorem Graded.CCtxDer.out_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, Graded.CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (Graded.CCtxDer.teqAt_of hE hI hW1 hL hSg hV he hC).out_eq hE hI hW1 hL γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **Two regions equal at a type have the same exits in every context typed with any rules**,
the rules `eq-effect` too, if the two sides of each axiom are equal at the type when they are
valid.  There is no derivation of an equation here. -/
theorem Graded.CCtxDer.exits_eq_of_teqAt (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (Graded.CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **(G6): two regions equal at a type have the same `out` in every context typed with any
rules**, divergence included, and it is not a fault; if the two sides of each axiom are equal at
the type when they are valid.  There is no derivation of an equation here. -/
theorem Graded.CCtxDer.out_eq_of_teqAt (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (Graded.CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 he hC).out_eq hE hI hW1 hL γ hp hj

/-- **Contextual equivalence from an equation derived with no law of threads.**  The equation
and the context may be derived with any rules, `eq-effect`, `det` and `fix-unif` too.  Then `C[r]`
and `C[r']` have the same `out`, divergence included, from each state of the precondition of the
context; and it is not a fault.  Nothing is asked of pools. -/
theorem Graded.CCtxDer.out_eq_of_eq_inner (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Graded.CCtxDer.out_eq_of_teqAt hE hI hW1 hL hSg hAx h𝓔
    (Graded.CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx he) hC γ hp hj

/-- **Contextual equivalence from an equation derived with the laws of threads.**  The equation
is derived with the rules `R`, and the equality of pools is to satisfy the laws, where `R true`
has the rule `law`, and to have what `det` and `fix-unif` ask, where `R true` has them.  The equation may use
the rules `eq-effect`, and the context is typed with any rules.  Then `C[r]` and `C[r']` have the
same `out` from each state of the precondition of the context; and it is not a fault. -/
theorem Graded.CCtxDer.out_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Graded.CCtxDer.proof_out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj

end CtxExits

end Ref

end SSA
