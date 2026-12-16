module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEqEff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqCtx.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
  {r r' : CTm9BA (thrD16 𝔸) Γ' ξ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}

/-- **A typed context of the standard model keeps equality at a type**: its subterms without the
hole may be typed with any rules. -/
theorem Graded.teqAt_plug_std {R : Bool → CRuleD16 → Prop} (h : TEqAt9BA L' r r' P') {Γ : Ctx sigD16} {ξ : Comp Γ}
    {l : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  Graded.CCtxDer.teqAt_plug equivariantD16 noInventD16 Heap.w1 localActD16
    specs_validD16 (fun h hv hv' => teqAt_ax9BA h hv hv') (Graded.eff_actValid 𝔸) h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem Graded.CEq.teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  Graded.teqAt_plug_std (Graded.CEq.teqAt_std_inner h) hC

/-- **Contextual equivalence for the exits at the standard model**, for an equation between
regions derived with no law of threads and locks, with any rules, `eq-effect` too: in every context
of the calculus, typed with any rules, from each state of the precondition of the context, the
scheduler has the same outcomes of the runs that exit on the two programs, and no run of either
faults. -/
theorem Graded.CEq.exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (Graded.CEq.teqAt_ctx_std_inner h hC).exits_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem Graded.CEq.exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts [] l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssnD16 (thrD16 𝔸) []}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w x ↔
        (modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w x) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  Graded.CEq.exits_ctx_std_inner h hC _ hp hj

/-- **Contextual equivalence at the standard model, (G6)**, for an equation between regions
derived with no law of threads and locks, with any rules, `eq-effect`, `det` and `fix-unif` too: in
every context of the calculus, typed with any rules, from each state of the precondition of the
context, the scheduler has the same `out` on the two programs, divergence included, and it is not
a fault. -/
theorem Graded.CEq.out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (Graded.CEq.teqAt_ctx_std_inner h hC).out_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem Graded.CEq.out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts [] l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssnD16 (thrD16 𝔸) []}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w =
      (modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  (Graded.CEq.out_ctx_std_inner h hC _ hp hj).1

/-- **Contextual equivalence at the standard model, from the laws of threads and locks for
pools**: an equation between regions derived with the rules `R`, the laws of threads and locks
and the rules `eq-effect` too, in a context typed with any rules, gives the same `out` of the two
programs, and it is not a fault.  If `R true` has the rule `det`, or `fix-unif`, the equality of
pools is to have what the rule asks. -/
theorem Graded.CEq.out_ctx_std_of_thr {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸))
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Graded.CCtxDer.out_eq_of_eq_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') (Graded.eff_actValid 𝔸) (fun _ => Graded.sat_poolEq_of_thr hThr) hDet hU h hC γ hp hj

end Std

end SSA
