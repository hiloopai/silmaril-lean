module

public import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqCtx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqCtx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **A typed context of the standard model keeps equality at a type**: its subterms without the
hole may be typed with any rules. -/
theorem teqAt_plug_stdRev {R : CRuleRev → Prop} (h : TEqAtRev L' r r' P') {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAtRev L (C.plug r) (C.plug r') P :=
  CCtxDerRev.teqAt_plug equivariant noInvent Heap.w1 localAct
    specs_valid w2 (fun h hv hv' => teqAt_axRev h hv hv') h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem CEqRev.teqAt_ctx_std_inner {R R' : CRuleRev → Prop}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAtRev L (C.plug r) (C.plug r') P :=
  teqAt_plug_stdRev (CEqRev.teqAt_std_inner h) hC

/-- **Contextual equivalence for the exits at the standard model**, for an equation between
regions derived with no law of threads and locks, with any rules, `eq-effect` too: in every context
of the calculus, typed with any rules, from each state of the precondition of the context, the
scheduler has the same outcomes of the runs that exit on the two programs, and no run of either
faults. -/
theorem CEqRev.exits_ctx_std_inner {R R' : CRuleRev → Prop}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEqRev.teqAt_ctx_std_inner h hC).exits_eq equivariant noInvent Heap.w1 localAct γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEqRev.exits_closed_ctx_std_inner {R R' : CRuleRev → Prop}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEqRev.exits_ctx_std_inner h hC _ hp hj

/-- **The same `out`, for programs of a bounded depth of thread nodes**: if the denotations of
`C[r]` and `C[r']` at `γ` are cut at a depth `k`, the scheduler has the same `out` on the two, and it
is not a fault. -/
theorem CEqRev.out_ctx_std_inner_of_depth {R R' : CRuleRev → Prop}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {k : ℕ}
    (hk : Tree.trunc k ((C.plug r).den γ) = (C.plug r).den γ)
    (hk' : Tree.trunc k ((C.plug r').den γ) = (C.plug r').den γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEqRev.teqAt_ctx_std_inner h hC).out_eq_of_depth equivariant noInvent Heap.w1 localAct γ hk hk'
    hp hj

end Std

end SSA
