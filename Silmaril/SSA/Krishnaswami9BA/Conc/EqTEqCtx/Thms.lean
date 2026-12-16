module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxSound.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqCtx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7) for the finite runs, for regions.**  The pools of two regions equal at a type have the
same ends and the same finite traces, at each part of the precondition. -/
theorem TEqAt9BA.showsFin {r r' : CTm9BA T Γ ξ l .reg} (h : TEqAt9BA L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  TEqAt9BA.proof_showsFin hE hI hW1 hL h hq hD hqD

variable [Nonempty T.Fml]

/-- **Two regions equal at a type have the same exits.**  From each state `h · g` where `(h, ∅)`
with a token is a part of the precondition at an environment `γ`, the scheduler has the same
outcomes of the runs that exit on the two, and no run of either faults.  For a closed program `γ`
is the environment of the empty context. -/
theorem TEqAt9BA.exits_eq {r r' : CTm9BA T Γ ξ l .reg} (h : TEqAt9BA L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r.den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r'.den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w :=
  TEqAt9BA.proof_exits_eq hE hI hW1 hL h γ hp hj

/-- **Two regions equal at a type have the same `out`**, divergence included, and it is not a
fault: from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an
environment `γ`.  It is (P7) and then adequacy for pools. -/
theorem TEqAt9BA.out_eq {r r' : CTm9BA T Γ ξ l .reg} (h : TEqAt9BA L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  PoolEqAt9BA.out_eq hE hI hW1 h.valid_left h.valid_right (h.poolEqAt hE hI hW1 hL) γ hp hj

end Exits

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem CCtxDer9BA.teqAt_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm9BA T Γ' ξ' l' .reg} (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt9BA L (C.plug r) (C.plug r') P :=
  (ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).1
    (CCtxDer9BA.sound_of hE hI hW1 hL hSg hV _ ((ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).2 he) hC)

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem CCtxDer9BA.teqAt_plug_noEqEffect {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (he : TEqAt9BA L' r r' P')
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  CCtxDer9BA.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn9BA.valid_std hE hI hW1 hL hSg hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **A context typed with any rules keeps equality at a type**, if the two sides of each axiom
are equal at the type when they are valid.  The subterms without the hole may be typed with the
rules `eq-effect`, `det` and `fix-unif`: equality at a type satisfies the laws that are not laws of
threads (`sat_ofTEq_inner`), keeps the predicates of effects (`keepsEff_ofTEq`), has what `det`
asks (`EqSem.ofTEq_detSound`) and has uniformity (`EqSem.ofTEq_unif`). -/
theorem CCtxDer9BA.teqAt_plug {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt9BA L (C.plug r) (C.plug r') P :=
  CCtxDer9BA.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => CDerOn9BA.safe_any hE hI hW1 hL hSg hAx hj) he hC

end Ctx

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Two regions equal at a type have the same exits in every typed context** whose subterms
without the hole are valid: from each state of the precondition of the context, the scheduler has
the same outcomes of the runs that exit on `C[r]` and `C[r']`, and no run of either faults. -/
theorem CCtxDer9BA.exits_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer9BA.teqAt_of hE hI hW1 hL hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **Two regions equal at a type have the same `out` in every typed context** whose subterms
without the hole are valid, divergence included; and it is not a fault. -/
theorem CCtxDer9BA.out_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer9BA.teqAt_of hE hI hW1 hL hSg hV he hC).out_eq hE hI hW1 hL γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **Two regions equal at a type have the same exits in every context typed with any rules**,
the rules `eq-effect` too, if the two sides of each axiom are equal at the type when they are
valid.  There is no derivation of an equation here. -/
theorem CCtxDer9BA.exits_eq_of_teqAt {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer9BA.teqAt_plug hE hI hW1 hL hSg hAx he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **(G6): two regions equal at a type have the same `out` in every context typed with any
rules**, divergence included, and it is not a fault; if the two sides of each axiom are equal at
the type when they are valid.  There is no derivation of an equation here. -/
theorem CCtxDer9BA.out_eq_of_teqAt {R : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : TEqAt9BA L' r r' P') {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer9BA.teqAt_plug hE hI hW1 hL hSg hAx he hC).out_eq hE hI hW1 hL γ hp hj

/-- **Contextual equivalence from an equation derived with no law of threads.**  The equation
and the context may be derived with any rules, `eq-effect`, `det` and `fix-unif` too.  Then `C[r]`
and `C[r']` have the same `out`, divergence included, from each state of the precondition of the
context; and it is not a fault.  Nothing is asked of pools. -/
theorem CCtxDer9BA.out_eq_of_eq_inner {R R' : Bool → CRuleD16 → Prop} {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer9BA.out_eq_of_teqAt hE hI hW1 hL hSg hAx
    (CDerOn9BA.teqAt_inner hE hI hW1 hL hSg hAx he) hC γ hp hj

/-- **Contextual equivalence from an equation derived with the laws of threads.**  The equation
is derived with the rules `R`, and the equality of pools is to satisfy the laws, where `R true`
has the rule `law`, and to have what `det` and `fix-unif` ask, where `R true` has them.  The equation may use
the rules `eq-effect`, and the context is typed with any rules.  Then `C[r]` and `C[r']` have the
same `out` from each state of the precondition of the context; and it is not a fault. -/
theorem CCtxDer9BA.out_eq_of_eq_thr {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : CDerOn9BA Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer9BA.proof_out_eq_of_eq_thr hE hI hW1 hL hSg hAx hLaw hDet hU he hC γ hp hj

end CtxExits

end Ref

end SSA
