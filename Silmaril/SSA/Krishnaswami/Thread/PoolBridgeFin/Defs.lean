module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeTrunc.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeFin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (P7) for the finite runs: `≈_T` gives the pools the same ends and the same finite traces
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

A finite run of a pool reads its trees to a finite depth of thread nodes.  So it is a run of the
pool of the trees cut at a depth, and a run of the pool of trees cut at a depth is a run of the
pool of the trees.

* `tr_rel`: a step or a move of a pool is one of a pool with the same table and parts, if the trees
  of the threads have the same roots (`Step.rel`, `Move.rel`).
* `reach_of_trunc`: a run of a pool whose trees are cut is a run of the pool of the trees.
* `reach_trunc`: a run of a pool is a run of the pool of its trees cut at a depth, for every depth
  above a bound that the run gives.
* `ShowsFinS`: the clauses `ends` and `covers` of `ShowsLeS`: what the pool of `c` shows in a finite
  run, the pool of `c'` shows.
* `Machine.TEq.showsFin`: **two trees equal at a type show the same in finite runs.**
* `Machine.TEq.equivS_of_depth`: two trees equal at a type that have a bounded depth of thread nodes
  show the same, in the four clauses.
* `ShowsInfS`: the clauses `divAt` and `infs`.  `Machine.TEq.equivS_of_inf`: two trees equal at a type
  show the same if each shows the divergences and the infinite runs of the other.

The clauses `divAt` and `infs` are not here for trees of unbounded depth.  The pool of a tree cut at
a depth diverges where a thread comes to the cut, so a divergence of the pools of the cut trees says
nothing of the trees.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## Pools with the same roots take the same steps -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two labels that are the same but for equal values are the same. -/
theorem LRel.eq {l l' : MvLbl 𝔸 W Fml X} (h : LRel Eq l l') : l' = l := by
  cases h <;> first | rfl | (rename_i hx; rw [hx])

variable {E : Env 𝔸 W Fml X}

/-! ## The roots of a tree and of the tree cut at a depth -/

/-- The first tree is the second cut at some depth. -/
def IsCut (a b : Tree (thrSigF 𝔸 Fml S).R X) : Prop := ∃ i, a = Tree.trunc i b

/-- The second tree is the first cut at a depth that is at least `j`. -/
def CutAbove (j : ℕ) (a b : Tree (thrSigF 𝔸 Fml S).R X) : Prop := ∃ i, j ≤ i ∧ b = Tree.trunc i a

/-! ## What a pool shows in a finite run -/

/-! `ShowsFinS`, the clauses `ends` and `covers` of `ShowsLeS`, is in `Thread/PoolLoopCong`. -/

/-- What the pool of `c` shows in an infinite run, the pool of `c'` shows, when the names `s` are
known: the clauses `divAt` and `infs` of `ShowsLeS`. -/
structure ShowsInfS (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop where
  /-- `D` -/
  divAt : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      DivAt M sem E D (Cfg.one T t c p o) q q' → DivAt M sem E D (Cfg.one T t c' p o) q q'
  /-- `A`, for an infinite trace -/
  infs : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) →
      Infs M sem E D (Cfg.one T t c p o) q → Infs M sem E D (Cfg.one T t c' p o) q

end Pool

end SSA
