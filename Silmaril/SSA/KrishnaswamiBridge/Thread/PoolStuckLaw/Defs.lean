module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuckLaw.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# Two laws that the stuck observation does not keep (notes/concurrent/refinement.md 4.1, 4.3)

With the fifth clause (`ShowsStuckS`, `SC/Thread/PoolStuck.lean`) two inequations of the order of pools fail,
at shares of locks.  Both hold of the order with four clauses (`LeS.acquire_release`,
`LeS.acquire_acquire`).

* `halfCell b R`: the half of the cell of a lock with the formula `R`, held if `b`.
* `join_cell`: two cells of one lock, as parts.
* `fitsAt_held`: the pool of one thread with the half of a lock that is held, beside the other half,
  held.
* `stuckAt_acquire_held`: a thread at `acquire ℓ`, beside the environment that does not move, with `ℓ`
  held in the table, is stuck at once.
* `not_stuckAt_ret`: the pool of `ret x` is not stuck beside the environment that does not move.
* `not_showsStuckS_acquire_release`: **`acquire ℓ; release ℓ; ret x ≤ ret x` fails with the fifth clause**, at the
  half of a lock with a precise formula: beside the environment that holds the lock and does not
  move, the left is stuck and the right is not.
* `cell2`, `tbl2`, `fitsAt_two`: a half of each of two locks, `ℓ` free and `m` held by the environment.
* `Env.acq`, `Env.acq_named`: the environment with one move, an `acquire ℓ`.
* `not_showsStuckS_acquire_acquire`: **`acquire-acquire` fails with the fifth clause**: beside the environment
  that holds `m` and may take `ℓ`, the left is stuck at the first state, and the right is not.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-! ## Cells -/

/-- The half of the cell of a lock with the formula `R`, held if `b`. -/
def halfCell (b : Bool) (R : Fml) : LCell Fml := ⟨1 / 2, b, R, by norm_num, by norm_num⟩

/-- A half that is held and a half that is not are the cell, held. -/
theorem cjoin_half (R : Fml) :
    Cell.cjoin (halfCell true R) (halfCell false R) (LCell.full true R) :=
  ⟨rfl, rfl, by show (1 : ℚ) = 1 / 2 + 1 / 2; norm_num, fun h => Bool.noConfusion h.2, rfl⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A lock that the environment holds -/

/-- The table with the one lock `ℓ`, with the formula `R`, held. -/
def heldTbl (ℓ : 𝔸) (R : Fml) : Tbl 𝔸 W Fml := ⟨FMap.single ℓ (R, .held), FMap.empty⟩

/-! ## Two locks: `acquire-acquire` fails with the fifth clause -/

variable (W) in
/-- The part with the cells of the two locks `ℓ` and `m`. -/
def cell2 (ℓ : 𝔸) (cℓ : LCell Fml) (m : 𝔸) (cm : LCell Fml) : Part 𝔸 W Fml :=
  (emp, FMap.empty, (FMap.single m cm).insert ℓ cℓ, FMap.empty)

/-- The table with the lock `ℓ`, with the formula `R`, free with the empty part, and the lock `m`, with the
formula `R'`, held. -/
def tbl2 (ℓ : 𝔸) (R : Fml) (m : 𝔸) (R' : Fml) : Tbl 𝔸 W Fml :=
  ⟨(FMap.single m (R', .held)).insert ℓ (R, .free emp), FMap.empty⟩

/-- The environment with two states and one move, an `acquire ℓ` of the empty part, from the first
state, whose part is `g₀`, to the second, whose part is `g₁`. -/
def Env.acq (X : Type u) (ℓ : 𝔸) (g₀ g₁ : Part 𝔸 W Fml) : Env 𝔸 W Fml X where
  Q := ULift Bool
  part q := cond q.down g₁ g₀
  move q B N l _ q' :=
    q.down = false ∧ q'.down = true ∧ B = ∅ ∧ N = ∅ ∧ l = .node (.acquire ℓ emp)

/-- The permutations do not move the two states. -/
instance Env.acq.instMulAction (ℓ : 𝔸) (g₀ g₁ : Part 𝔸 W Fml) :
    MulAction (FinPerm 𝔸) (Env.acq X ℓ g₀ g₁).Q where
  smul _ u := u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Pool

end SSA
