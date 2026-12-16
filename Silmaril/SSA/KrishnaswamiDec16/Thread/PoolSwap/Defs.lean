module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSwap.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A step of the parent, in the pool that has forked and in the other pool (theorems.md (L2))

The pools of `FJThr`: in `σ` the thread `t` has the part `ps`; in `τ` the thread `a`, which `t` has forked,
has the part `px` of it, and `t` has the other side `pp` of it and the handle of `a`.  The laws
`fork-first` and `fork-past` have the parent at the same tree `x` in both, with other continuations.
A step of the parent in one pool is its step in the other: the two parts are the common part
`pp` with two frames, the part `px` of the child and the handle of `a`.  The frame is changed in two
steps, of which the second needs that the thread is safe: first the other frame is added
(`Step.frame`), and then the first is taken away (`Step.unframe`), from the part with which the
thread of the other pool is safe.

* `bigJoin_move2`: a product, with other parts at two slots that have the same product.
* `EmpThr`, `Step.emp_thr`, `Step.unemp_thr`: a step of a thread, with the part of another thread in the
  part of the environment.
* `FJThr.merged`: the pool `τ` with the part of the child in the part of the parent.
* `FJThr.step_down_all`, `FJThr.step_up_all`: a step of the parent, when the child has nothing.
* `FJThr.step_par_down`: **a step of the parent in `τ` is its step in `σ`**, if the thread is safe in `σ`.
* `FJThr.step_par_up`: **a step of the parent in `σ` is its step in `τ`**, if the thread is safe in `τ`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-! ## The part of a thread, in the part of the environment -/

/-- The pool `τ₀` is `τ` with nothing in the part of the thread `a`, which has `px` in `τ`. -/
def EmpThr (a : 𝔸) (ca : Tree (thrSigF 𝔸 Fml S).R X) (px : Part 𝔸 W Fml)
    (τ τ₀ : Cfg 𝔸 S W Fml X) : Prop :=
  τ₀ = τ.setThr a ca emp ∧ τ.pool.val a = some (ca, px)

end Pool

end SSA
