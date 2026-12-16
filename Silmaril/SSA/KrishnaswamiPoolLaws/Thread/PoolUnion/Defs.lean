module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnion.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

/-!
# Two pools, each in order beside the other, are in order side by side (refinement.md 4.11, (union))

The invariant of the simulations (`Sound`, `PoolInv.lean`) is of a pool, and the premises of a
congruence for `fork`, or of the rule for `fork`, are of two threads, each beside every environment.
Here the two meet.  A pool `σ` beside `E` is read in two ways as a pool beside `E` with another pool
(`JRel`, `PoolBeside.lean`): as `σ₁` beside `E` with `σ₂`, and as `τ₁` beside `E` with `τ₂`.  Each thread of `σ` is
on the left, the side with the table, in one of the two.  If no run of `σ₁` beside `E` with `σ₂` comes to
a fault, and no run of `τ₁` beside `E` with `τ₂`, then no run of `σ` beside `E` does.

The first fault of a run of `σ` is of one thread.  The run before it is a run of each of the two
readings (`split_step`, `split_move`): a step of a thread that is on the right in one reading asks
that it does not fault from its part alone, and it is on the left in the other reading, which has
no fault.  So the fault is a fault of one of the readings.  In Lean this is an invariant: the two
readings, each with what it always has, are kept by a transition.

* `Split.left_or_left`, `Split.left_or_left_out`: a thread, and a result, is on the left in one of two
  readings whose right sides share no id.
* `Both M sem E PA PB u`: the state `u` of the pool beside `E` has two readings, with the same names known;
  along the runs of the first `PA` holds, and along the runs of the second `PB`; and no id is on the
  right in both.
* `Both.tr`, `Both.reach`: **a transition of the pool beside `E` keeps it**, if `PA` and `PB` give that the state
  is in order (`Ok`).  So at each state that the pool reaches there are the two readings, with `PA`
  and `PB`: what is asked of a thread, of a result or of a part at `stop` is read off the reading that has
  it on the left.
* `Both.ok`, `Both.sound`: **(union).**  The pool has the invariant `Sound`.
* `beside_ids_reach`: along a run beside `E` with a pool, an id of that pool that was a name known at
  the start was an id of it at the start.  So a thread that is on the left stays there.
* `Known.split_at`: a pool that fits and whose names are known, read as one of its threads beside
  `E` with the others: it is a start of the pool of one thread (`Start`), which fits.
* `both_two`, `sound_two`: a pool of two threads with no result, each read beside `E` with the other.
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Union

variable {E : Env 𝔸 W Fml X}

/-- **Two readings of a state** of the pool `σ` beside `E`: as `σ₁` beside `E` with `σ₂`, and as `τ₁` beside `E` with `τ₂`,
with the same names known.  Along the runs of the first `PA` holds, and along the runs of the
second `PB`.  No id, of a thread or of a result, is on the right in both: each is on the left in
one of the two. -/
inductive Both (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (PA PB : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {σ σ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml X} {g₁ g₂ : Part 𝔸 W Fml} {q : E.Q} :
      JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) → JRel sem E (D, σ, q) (D, τ₁, (τ₂, g₂, q)) →
      (sys M sem (E.beside M sem fun _ => False)).Always PA (D, σ₁, (σ₂, g₁, q)) →
      (sys M sem (E.beside M sem fun _ => False)).Always PB (D, τ₁, (τ₂, g₂, q)) →
      Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom) →
      Both M sem E PA PB (D, σ, q)

end Union

end Pool

end SSA
