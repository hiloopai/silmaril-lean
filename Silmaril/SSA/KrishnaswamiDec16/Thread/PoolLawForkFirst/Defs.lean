module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnstop.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolChildRun.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The law `fork-first` for pools (equations.md 4.12, theorems.md (L2))

`fork[P, Q] c (a. d; x. join a; r x) ≃ c; d; x. r x`, for a child `c` of actions of the model that do not
consult the frame, safe in the total mode with its part.  On the left the parent runs `d` while
the child runs `c`, and joins the child after `d`; on the right `c` runs before `d`.

From left to right.  Until the `fork` the two pools have one thread and the moves of the
environment are the same.  After the `fork` the child runs first (`local_first`), and its steps
alone are steps of the thread on the right (`FJThr.trun_down`).  Then the child is at `stop`, and
the parent is in `d` as the thread on the right is: a step of the parent is a step of that thread
(`FJThr.step_par_down`).  The `stop` of the child is no step of the right, and after it the pool
is related to the right through the pool before it (`Step.unstop`, `Move.unstop`).  The `join` is no
step of the right, and after it the pools are the same.

From right to left.  The thread on the right runs `c` first (`local_first`).  The left forks, with
an id that is not known after those steps, and the child takes the same steps
(`FJThr.trun_up`).  Then a step of the thread in `d` is a step of the parent
(`FJThr.step_par_up`); when `d` has returned, the child stops and the parent joins it before the
next step of the right.

* `ffK`: the continuation of the `fork`.
* `FSRel`, `fs_isim`: the pool that has forked, whose child is at `stop` or has stopped, and the
  other pool, along a run of the first.
* `BFRel`, `bf_isim`: the same, along a run of the second.
* `LeS.fork_first`, `LeS.first_fork`, `EquivS.fork_first`: **`fork-first`.**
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- The continuation of the `fork`: the parent runs `d`, joins the child and goes on with `r`, and the
child runs `c` and stops. -/
noncomputable abbrev ffK {P Q : Fml}
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zc Zd : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Zc) (d : Tree (thrSigF 𝔸 Fml S).R Zd)
    (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim (fun a => Tree.bind d fun x => joinN a (r x)) fun _ => Tree.bind c fun _ => stopN κs

/-! ## From left to right, when the child is at `stop` -/

/-- The pool that has forked, whose child is at `stop` or has stopped, and the other pool, along
a run of the first: the parent is in the middle of `d` as the thread of the other pool is; or the
parent has joined the child, and the pools are the same. -/
inductive FSRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (Q : Fml) (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps →
      FSRel M sem E t Q κs r 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | stopped {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps →
      FSRel M sem E t Q κs r 1 (D, τ.stopThr a Q pq, q) (D', σ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      FSRel M sem E t Q κs r 0 u w

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

/-! ## From right to left, when the child is at `stop` -/

/-- The pool that has forked, whose child is at `stop`, and the other pool, along a run of the
second: the thread is in the middle of `d` as the parent is; or the parent has joined the child,
and the pools are the same. -/
inductive BFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the child is at `stop` -/
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (x.bind fun v => joinN a (r v)) pp' →
      pq ∈ sem Q → Known E D σ q → Fits sem τ (E.part q) →
      BFRel M sem E t Q κs r 0 (D, σ, q) (D', τ, q)
  /-- the parent has joined the child -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      BFRel M sem E t Q κs r 0 u w

end Sim

/-! ## The law -/

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- The two pools before the `fork`: of one thread, with the same table.  The pool of the `fork` is
good and its names are known. -/
inductive FLd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zc Zd : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Zc) (d : Tree (thrSigF 𝔸 Fml S).R Zd)
    (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out,
        rest⟩ : Cfg 𝔸 S W Fml X) q →
      GoodRev M sem D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
        out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) →
      FLd M sem E t P Q κs c d r p D₀
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
          q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)

end Law

end Pool

end SSA
