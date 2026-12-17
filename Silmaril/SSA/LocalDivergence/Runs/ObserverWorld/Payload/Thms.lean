module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Square
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Runs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Names

/-!
# Observer-state renaming with the table held fixed can fail

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld.Payload

open Nom SepAlg Pool
open _root_.SSA.Designated.Ref.RunLimit
open SplitJoin (Owned)
open LockBudget (names data share holding predicate)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- The source and target loops are bottom, at every input. -/
theorem silent {X : Type} (x : X) : Tree.dagger body x = ⊥ := Proofs.silent x

/-- The body equation holds at every input and part in the original equality on runs. -/
theorem square : Square (poolEqRuns ℕ) ∅ Set.univ Set.univ ∅ body body erase :=
  Proofs.square

/-- Only the lock, its protected location and the root ID are permanent parameters. -/
theorem named : observer.Named names := Proofs.named

/-- Even relative to those permanent parameters, exchanging 3 and 4 is private. -/
theorem private_pair : UniformSwap.Contact.PrivateSwap names erase 3 (share false) 3 4 :=
  Proofs.private_pair

theorem table_smul {π : FinPerm ℕ} (fix : ∀ k ∈ names, π k = k) (i : ℕ) :
    π • table i = table (π i) :=
  Proofs.table_smul fix i

variable {D : Finset ℕ} {x i j : ℕ}

theorem start (sub : names ⊆ D) (hi : i ∈ D) (hj : j ∈ D) :
    Start observer D (table i) 2 (share false) none (.inl j) :=
  Proofs.start sub hi hj

/-- Both the matching and the mismatching starts fit and are sound. -/
theorem legal (sub : names ⊆ D) (hi : i ∈ D) (hj : j ∈ D) :
    Known observer D (pool x i) (.inl j) ∧ Sound (model ℕ).Mt (thr ℕ).sem observer (D, pool x i, .inl j) :=
  Proofs.legal sub hi hj

/-- A single acquisition enables an infinite sequence of quiet marks. -/
theorem infs_iff (D : Finset ℕ) (x i j : ℕ) :
    Infs (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl j) ↔ i = j :=
  Proofs.infs_iff D x i j

/-- The endpoint is the observer's state *after* acquiring the lock. -/
theorem divAt_iff (D : Finset ℕ) (x i j : ℕ) :
    DivAt (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl j) (.inr j) ↔ i = j :=
  Proofs.divAt_iff D x i j

/-- Reserve a fresh atom. Moving just the observer breaks the test.
Moving the payload too restores it, without changing the loop input. -/
theorem separated :
    let D := insert 3 names
    let V := insert 4 D
    4 ∉ D ∧ Infs (model ℕ).Mt (thr ℕ).sem observer D (pool 3 3) (.inl 3) ∧
    ¬ Infs (model ℕ).Mt (thr ℕ).sem observer V (pool 3 3) (.inl 4) ∧
    Infs (model ℕ).Mt (thr ℕ).sem observer V (pool 3 4) (.inl 4) := by
  exact ⟨by simp [names], (infs_iff _ _ _ _).mpr rfl,
    fun h => (by decide : 3 ≠ 4) ((infs_iff _ _ _ _).mp h), (infs_iff _ _ _ _).mpr rfl⟩

end
end SSA.Designated.SC.Std.ObserverWorld.Payload
