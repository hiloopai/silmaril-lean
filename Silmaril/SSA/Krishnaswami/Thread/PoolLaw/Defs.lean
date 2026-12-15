module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of threads and locks: what the proofs share (equations.md 4.12; theorems.md (L2))

A law of locks relates two pools of one thread.  One of them takes steps that the other does
not take, and until the two trees are the same the two pools have one thread each.

* `Sys.ISim U V R`: the relation `R`, which has an index, is kept by the steps and the moves of `U`.
  A step of `U` is one step of `V` or more, or it is no step of `V` and the index goes down.
  `Sys.ISim.reach`, `Sys.ISim.div`, `Sys.ISim.inf`: the runs of `U` are had by `V`.
* `PoolLe.of_isim`: two pools in such a relation, from the same names known, are in the order.
* `PoolLe.of_sreach`: **a pool that comes by steps to another pool, knowing more, shows what that
  pool shows.**  The names that it has learnt on the way are renamed in the runs (`more_sim`).
* `Lbl.lockOf`, `Tbl.lkSet`, `TAct.lkSet`: a node that is not at the lock `ℓ` is done in the same way
  on a table whose entry of `ℓ` is another, or is not there.
* `no_cell_of_full`, `no_two_held`, `TAct.lockOf_ne_of_full`, `TAct.lockOf_ne_of_held`: beside a part
  with the whole cell of `ℓ`, and beside a part with a held cell of `ℓ` when `ℓ` is held, no node
  is at `ℓ`.
* `Lbl.IsLk`, `TAct.fitsAt_thr_lk`: an `acquire`, a `release` and a `destroy` done by a thread keep the fit,
  and the whole has the same first component and the same run tokens.
* `Step.newlock_inv`, `Step.destroy_inv`, `Step.acquire_inv`, `Step.release_inv`: the step of a thread
  at a node of a lock.
* `EMove.one_tbl`: **a move beside the pool of one thread is a move beside another pool of one
  thread**, whose table is that of the first changed by `f`, if the nodes done with the part of the
  environment commute with `f`, and the second pool fits where the first does.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## A relation with an index -/

namespace Sys

variable {St St' : Type*}

/-- Under `R`, which has an index, a step of `U` is one step of `V` or more, or it is no step of `V`
and the index goes down.  A move is a move, marked if the first is.  A state at `⊥` comes by
steps to a state at `⊥`. -/
structure ISim (U : Sys St) (V : Sys St') (R : ℕ → St → St' → Prop) : Prop where
  /-- a step is one step or more, or none -/
  step : ∀ n u v u', R n u v → U.step u u' →
    (∃ m v₁ v', V.step v v₁ ∧ V.SReach v₁ v' ∧ R m u' v') ∨ (∃ m, m < n ∧ R m u' v)
  /-- a move is a move, marked if the first is -/
  move : ∀ n u v b u', R n u v → U.move u b u' →
    ∃ m b' v', V.move v b' v' ∧ (b = true → b' = true) ∧ R m u' v'
  /-- a state at `⊥` comes to one -/
  bot : ∀ n u v, R n u v → U.bot u → ∃ v', V.SReach v v' ∧ V.bot v'

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-! ## The table with another entry of a lock -/

/-- The lock that a node is at. -/
def Lbl.lockOf : Lbl 𝔸 W Fml → Option 𝔸
  | .newlock ℓ _ _ => some ℓ
  | .acquire ℓ _ => some ℓ
  | .release ℓ _ => some ℓ
  | .destroy ℓ _ => some ℓ
  | _ => none

/-- The node is an `acquire`, a `release` or a `destroy`. -/
def Lbl.IsLk : Lbl 𝔸 W Fml → Prop
  | .acquire _ _ => True
  | .release _ _ => True
  | .destroy _ _ => True
  | _ => False

/-- The table with the entry `o` of the lock `ℓ`, or with none. -/
def Tbl.lkSet (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) : Option (Fml × LockE (Part 𝔸 W Fml)) → Tbl 𝔸 W Fml
  | none => T.lkDel ℓ
  | some e => T.lkIns ℓ e

end Pool

end SSA
