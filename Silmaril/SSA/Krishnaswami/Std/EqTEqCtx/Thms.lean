module

public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami.Std.Ctx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqCtx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqCtx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Contextual equivalence for the exits at the standard model, with `eq-effect`
(notes/concurrent/theorems.md (T3), (T4), (G6))

`Std/Ctx.lean` has, for an equation derived with no law of threads and locks and without
`eq-effect`, the same `out` in every context typed without `eq-effect`: it goes by the equality of
pools, which is not known to keep the predicates of effects.  Here the equation and the context
may use any rules, `eq-effect` too, and the conclusion is for the runs that exit: it goes by
equality at a type, which keeps the predicates of effects (`keepsEff_teqEq`) and gives the finite
half of the order of pools (`poolBridgeTFin`).  There is no hypothesis.

* `CEq.teqAt_ctx_std_inner`: an equation between regions of the standard model derived with no law
  of threads and locks, with any rules, makes `C[r]` and `C[r']` equal at the type, for every typed
  context `C` of the calculus, typed with any rules.
* `CEq.exits_ctx_std_inner`: **contextual equivalence for the exits**: from every state of the
  precondition of the context, the scheduler has the same outcomes of the runs that exit on `C[r]`
  and `C[r']`, and no run of either faults.
* `CEq.exits_closed_ctx_std_inner`: the same for a closed program `C[r]`, from `obs(⊤, ∅)`.
* `CEq.out_ctx_std_inner_of_depth`: the same `out`, if the denotations of `C[r]` and `C[r']` are cut
  at a depth of thread nodes.
* `prog3_exits_ctx`: the equation of `Std/EqExample.lean`, in the context `let k' = k; −`.
-/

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
theorem teqAt_plug_std {R : CRule → Prop} (h : TEqAt L' r r' P') {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_plug equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise)
    specs_valid w2 (fun h hv hv' => teqAt_ax h hv hv') h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem CEq.teqAt_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  teqAt_plug_std (CEq.teqAt_std_inner h) hC

/-- **Contextual equivalence for the exits at the standard model**, for an equation between
regions derived with no law of threads and locks, with any rules, `eq-effect` too: in every context
of the calculus, typed with any rules, from each state of the precondition of the context, the
scheduler has the same outcomes of the runs that exit on the two programs, and no run of either
faults. -/
theorem CEq.exits_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEq.teqAt_ctx_std_inner h hC).exits_eq equivariant noInvent Heap.w1 localAct γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq.exits_closed_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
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
  CEq.exits_ctx_std_inner h hC _ hp hj

/-- **The same `out`, for programs of a bounded depth of thread nodes**: if the denotations of
`C[r]` and `C[r']` at `γ` are cut at a depth `k`, the scheduler has the same `out` on the two, and it
is not a fault. -/
theorem CEq.out_ctx_std_inner_of_depth {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {k : ℕ}
    (hk : Tree.trunc k ((C.plug r).den γ) = (C.plug r).den γ)
    (hk' : Tree.trunc k ((C.plug r').den γ) = (C.plug r').den γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEq.teqAt_ctx_std_inner h hC).out_eq_of_depth equivariant noInvent Heap.w1 localAct γ hk hk'
    hp hj

/-- The equation of `Std/EqExample.lean` in the context `let k' = k; −`: the two programs have the
same outcomes of the runs that exit, and neither faults. -/
theorem prog3_exits_ctx {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (model 𝔸).env []))))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.exits_closed_ctx_std_inner (R' := CRule.NoEqEffect) (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

end Std

end SSA
