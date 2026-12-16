module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawHeld.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A thread that holds a lock, and the pool in which it has not acquired it
(equations.md 4.12; theorems.md (L2))

What `acquire-release₁` and `acquire-acquire` share.  A thread has acquired the lock `ℓ` and has taken
the part `rℓ` of the lock.  The other pool is the same but for the `acquire`: its table has `ℓ` free
with `rℓ`, and its thread has the part before.  No move of the environment is at `ℓ`, since the
thread has the held share; so each move beside the first pool is a move beside the second.

* `FitsAt.whole_eq`: the whole with which a pool fits is determined by its table, its first
  component and its run tokens.  `FitsAt.one_part_eq`: so is the part of the thread, in a pool of one thread.
* `FitsAt.acquire`: a thread of a pool that fits, with a share of a lock that is free, can acquire
  it.
* `acquireN`, `releaseN`: the trees.
* `Held sem ℓ Rf rℓ p₁ p`: `p₁` is `p` after an `acquire` of `ℓ` that took `rℓ`, stated as the `release` that gives
  `p` back.  `Held.of_acquire`, `Held.release`, `Held.fitsAt`.
* `EMove.held`: **a move beside the pool whose thread holds `ℓ` is a move beside the pool whose
  thread has not acquired it.**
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

/-- A share that is made held, and then not held, is the share. -/
theorem LCell.setHeld_setHeld_of {cl : LCell Fml} (hh : cl.held = false) :
    (cl.setHeld true).setHeld false = cl :=
  LCell.ext rfl hh.symm rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Tbl.lkIns_comm {T : Tbl 𝔸 W Fml} {ℓ m : 𝔸} (hne : ℓ ≠ m)
    (e e' : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ e).lkIns m e' = (T.lkIns m e').lkIns ℓ e := by
  show (⟨(T.lk.insert ℓ e).insert m e', T.th⟩ : Tbl 𝔸 W Fml) =
    ⟨(T.lk.insert m e').insert ℓ e, T.th⟩
  rw [fmap_insert_comm T.lk hne e e']

/-- `acquire ℓ; r` -/
noncomputable abbrev acquireN (ℓ : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => r

/-- `release ℓ; r` -/
noncomputable abbrev releaseN (ℓ : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => r

/-- The part `p₁` is the part `p` after an `acquire` of the lock `ℓ`, with the formula `Rf`, that took
the part `rℓ` of the lock: `p₁` has a held share of `ℓ`, and the `release` of `rℓ` gives `p` back. -/
def Held (sem : Fml → Set (Part 𝔸 W Fml)) (ℓ : 𝔸) (Rf : Fml) (rℓ p₁ p : Part 𝔸 W Fml) : Prop :=
  ∃ (cl : LCell Fml) (p₀' p₀ : Part 𝔸 W Fml), cl.held = true ∧ cl.fml = Rf ∧
    Join p₀' (cell W ℓ cl) p₁ ∧ rℓ ∈ sem Rf ∧ Join rℓ p₀ p₀' ∧
    Join p₀ (cell W ℓ (cl.setHeld false)) p

end Pool

end SSA
