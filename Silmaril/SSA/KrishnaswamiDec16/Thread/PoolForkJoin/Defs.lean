module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolThSet.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.ChildStops.Thms
public import Silmaril.SSA.ThreadLaws.ForkJoin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForkJoin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool that has forked a thread, and the pool that runs its body (equations.md 4.12, `fork-join`)

The law `fork-join` relates a pool whose thread `t` has forked `a` and waits at `join a`, and a pool
whose thread `t` runs the body of `a` itself.  The first has a thread, an entry, a run token and a
handle that the second has not.  Here are the steps and the fit of one in the terms of the
other.

* `Tree.bind_eq_node`, `Tree.bind_ne_ret_of_ne`: the root of `x ; k`, for `x` that is not a leaf.
* `Step.cont`: **a step of a thread at `x ; k` is a step of the thread at `x ; k'`**, to the same subtree
  of `x`, if `x` is not at a leaf or at `stop`, and the child of a `fork` at the root of `x` is the same
  with `k` and with `k'`.
* `FitsAt.fork`, `FitsAt.unfork`: **the pool after a `fork` fits where the pool before does, and conversely**
  while the child runs, with the same state of the model.  The part that the child has need not
  be in the formula of the `fork`: these are the pools in the middle of a run.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- The pool `τ` has what the pool `σ` has, and a thread `a` that `σ` has not: its entry in the table,
running with `Q`, and its run token.  The threads other than `t` and `a` are the same. -/
structure FJ (a t : 𝔸) (Q : Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the table -/
  tbl : τ.toTbl = σ.toTbl.thIns a (Q, .running)
  /-- `a` has no entry in `σ` -/
  na : σ.th.val a = none
  /-- `a` is no thread of `σ` -/
  no_a : σ.pool.val a = none
  /-- the other threads -/
  thr : ∀ s, s ≠ t → s ≠ a → τ.pool.val s = σ.pool.val s
  /-- the run token of `a` -/
  tok_a : τ.tok.val a = some Q
  /-- `a` has no run token in `σ` -/
  no_tok : σ.tok.val a = none
  /-- the other run tokens -/
  tok : ∀ s, s ≠ a → τ.tok.val s = σ.tok.val s
  /-- the outbox -/
  out : τ.out = σ.out
  /-- `a` has no result -/
  no_out : σ.out.val a = none
  /-- the rest -/
  rest : τ.rest = σ.rest

/-- The two pools, with what the threads `t` of the first and `t` and `a` of the second are. -/
def FJL (a t : 𝔸) (Q : Fml)
    (L : Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) → Prop)
    (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  FJ a t Q σ τ ∧ L (σ.pool.val t) (τ.pool.val t) (τ.pool.val a)

/-- **A pool, and the pool with one thread more, forked by the thread `t`.**  In `σ` the thread `t`
is at `cs` with the part `ps`.  In `τ` the thread `a` is at `ca` with the part `px`, and `t` is at `ct` with the
part `pp'`, which is `pp` and the handle of `a`; and `ps` is `px` and `pp`. -/
structure FJThr (a t : 𝔸) (Q : Fml) (cs ct ca : Tree (thrSigF 𝔸 Fml S).R X)
    (pp pp' px ps : Part 𝔸 W Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the pools -/
  fj : FJ a t Q σ τ
  /-- the thread, in the first -/
  thr_s : σ.pool.val t = some (cs, ps)
  /-- the parent -/
  thr_t : τ.pool.val t = some (ct, pp')
  /-- the child -/
  thr_a : τ.pool.val a = some (ca, px)
  /-- the part of the child and the other side -/
  split : Join px pp ps
  /-- the handle -/
  hd : Join pp (hdl W a Q) pp'
  /-- the child is not the parent -/
  ne : a ≠ t

/-- **The two pools in the middle of the body.**  In `σ` the thread `t` is at `x ; r` with the part
`ps`.  In `τ` the thread `a` is at `x ; stop` with the part `px`, and `t` is at `join a; r` with the part `pp'`,
which is `pp` and the handle of `a`; and `ps` is `px` and `pp`. -/
abbrev FJMid (a t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (pp pp' : Part 𝔸 W Fml) {Z : Type u}
    (x : Tree (thrSigF 𝔸 Fml S).R Z) (px ps : Part 𝔸 W Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  FJThr a t Q (Tree.bind x fun _ => r) (joinN a r) (Tree.bind x fun _ => stopN κs) pp pp' px ps σ τ

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

/-- What the three threads are. -/
def ThrL (cs ct ca : Tree (thrSigF 𝔸 Fml S).R X) (pp' px ps : Part 𝔸 W Fml)
    (u v w : Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)) : Prop :=
  u = some (cs, ps) ∧ v = some (ct, pp') ∧ w = some (ca, px)

/-- What the threads are, in the middle of the body. -/
abbrev MidL (a : 𝔸)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (pp' : Part 𝔸 W Fml) {Z : Type u}
    (x : Tree (thrSigF 𝔸 Fml S).R Z) (px ps : Part 𝔸 W Fml)
    (u v w : Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)) : Prop :=
  ThrL (Tree.bind x fun _ => r) (joinN a r) (Tree.bind x fun _ => stopN κs) pp' px ps u v w

end Mid

end Pool

end SSA
