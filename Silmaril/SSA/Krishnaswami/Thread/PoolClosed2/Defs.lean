module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs of the scheduler's pool, with names that avoid what another system knows

A step of the pool of `Thread/Pool.lean` makes names that are new for the state of the scheduler and
for the state of the model.  A system that is run beside it may know more names.  For an
equivariant machine a run of the pool has the outcome of a run in which each step avoids what the
other system knows then.

* `PoolStep.disjoint_st`, `PoolStep.disjoint_w`: the names that a step makes are new.
* `PoolStep.smul`: the steps of the pool are equivariant.
* `PoolExitsN M n`: the runs of the pool that exit in `n` steps, with `PoolExits.exitsN`,
  `PoolExitsN.exits` (they are the runs that exit) and `PoolExitsN.smul` (they are equivariant).
* `Chain T a B a'`: a run of a system `T` whose steps make names, with the names made.
* `PoolExits.chain`: let `R` relate the configurations of the pool to the states of `T`, and let each
  step of the pool whose names avoid `F a` be a step of `T` from `a`, to a related state.  Then a run
  of the pool that exits has the outcome of a run of the pool that is a run of `T`.
* `diverges_run_step`: a run of `run σ` that diverges has a thread at `⊥`, or a step of the pool whose
  names avoid a given set, after which it diverges.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

/-- A run of the pool that exits, with the number of its steps. -/
inductive PoolExitsN (M : Machine 𝔸 S W) : ℕ → St 𝔸 S X → W → Finset 𝔸 → X → W → Prop
  | done {σ : St 𝔸 S X} {w : W} {x : X} : σ.Done x → PoolExitsN M 0 σ w ∅ x w
  | step {n : ℕ} {σ σ' : St 𝔸 S X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} :
      PoolStep M σ w B σ' w' → PoolExitsN M n σ' w' B' x w'' →
      PoolExitsN M (n + 1) σ w (B ∪ B') x w''

/-- A run of a system whose steps make names: the names made are those of its steps. -/
inductive Chain {α : Type*} (T : α → Finset 𝔸 → α → Prop) : α → Finset 𝔸 → α → Prop
  | refl (a : α) : Chain T a ∅ a
  | step {a a₁ a' : α} {B B' : Finset 𝔸} : T a B a₁ → Chain T a₁ B' a' → Chain T a (B ∪ B') a'

end Machine

end SSA
