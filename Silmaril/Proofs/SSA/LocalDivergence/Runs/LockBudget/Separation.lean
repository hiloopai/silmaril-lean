module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Flip
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Word
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Order

/-!
# The missing observation and the original square

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Designated.Ref.RunLimit
open Sys.MarkBudget

theorem separated (D : Finset ℕ) :
    system.Inf (D, atStage .extra, .wait) ∧ ¬ system.Inf (D, initial, .wait) :=
  ⟨(replay named word).inf rfl (unlimited D), no_infs D⟩

private theorem replay_can {s : Finset ℕ × Config × Cursor observer} {k}
    (h : Can scheduled k s) : Can system k (s.1, s.2.1, s.2.2.state) := by
  have go := replay (M := (model ℕ).Mt) (sem := (thr ℕ).sem) named word
  induction h with
  | zero => exact .zero
  | more a _ ih =>
    obtain ⟨_, _, move, eq, rfl⟩ := go.move _ _ _ _ rfl a
    exact .more (eq rfl ▸ move) ih
  | pre a _ ih =>
    rcases a with step | ⟨_, b⟩
    · obtain ⟨_, e, rfl⟩ := go.step _ _ _ rfl step
      exact .pre (.inl e) ih
    · obtain ⟨_, _, e, _, rfl⟩ := go.move _ _ _ _ rfl b
      exact .pre (.inr ⟨_, e⟩) ih

theorem capacity (D : Finset ℕ) (n k : ℕ) :
    Can system k (D, atStage (.spend n), .wait) ↔ k ≤ n :=
  ⟨cap, fun le => can_le (replay_can (spend_marks n D)) le⟩

theorem counting_path (i : ℕ) :
    system.step (names, atStage (.count i), .wait) (names, atStage (.count (i + 1)), .wait) ∧
    (∀ b t, ¬ system.move (names, atStage (.count i), .wait) b t) ∧
    Many scheduled (names, atStage (.count i), ⟨.wait, [], 0⟩) :=
  ⟨advance subset_rfl start fits (count_eq i) true, disabled names (.count i), many names i⟩

theorem completed (n : ℕ) :
    ∃ V, scheduled.Reach (names, initial, ⟨.wait, [], 0⟩) (V, atStage (.spend 0), ⟨.wait, [], n⟩) ∧
      system.step (V, atStage (.spend 0), .wait) (V, atStage (.spend 0), .wait) ∧
      ∀ b t, ¬ system.move (V, atStage (.spend 0), .wait) b t := by
  obtain ⟨V, p⟩ := finish n
  have inc : names ⊆ V := reach_names p
  exact ⟨V, p, advance inc (start.mono inc) fits idle_eq true, disabled V _⟩

theorem order :
    LeRet (model ℕ).Mt (thr ℕ).sem names (run (.count 0)) (run .extra) (share false) ∧
    ¬ LeRet (model ℕ).Mt (thr ℕ).sem names (run .extra) (run (.count 0)) (share false) := by
  have weak := fun s => (validity s).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  constructor
  · refine ⟨weak _, weak _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _ _ _ _ _ _ sub st _ fit _ _
      exact ((agree sub st fit).1 _ _).mpr
    · intro _ _ _ _ _ _ _ sub st _ fit _
      exact ((agree sub st fit).2.1 _).mpr
    · intro _ _ _ _ _ _ _ sub st _ fit _
      exact ((agree sub st fit).2.2.1 _).mpr
    · intro _ _ _ _ _ _ _ sub st _ fit yes
      exact Sys.Inf.of_reach (.step (advance sub st fit extra_eq false)) yes
    · intro _ _ _ _ _ _ _ sub st _ fit _
      exact ((agree sub st fit).2.2.2 _).mpr
  · intro cmp
    obtain ⟨yes, no⟩ := separated names
    exact no (cmp.shows.infs observer names _ _ _ _ subset_rfl start
      (stopOk_empty _) (fits_one_iff.mp fits) yes)

open Pool.UniformSwap

theorem forkFree (s : Stage) : ForkFree (body s) := by
  have ch : ∀ x y : Unit ⊕ Stage, ForkFree (flip (Tree.ret x) (Tree.ret y)) := by
    intro x y
    apply Machine.Acts.node_intro (by intro e; cases e)
    rintro (_ | _) <;> exact Machine.Acts.ret _ _
  have put : ∀ x : Unit ⊕ Stage, ForkFree (send (Tree.ret x)) := by
    intro x
    repeat' first | apply Machine.Acts.node_intro (by intro e; cases e) | intro _
    exact Machine.Acts.ret _ _
  rcases s with n | n | (_ | n) | _ | _ <;> first | exact ch _ _ | exact put _

theorem distinct_images {Z : Type} [Nominal ℕ Z] {Q : Set (Unit × Owned)}
    {J : Set (Stage × Owned)} {J' : Set (Z × Owned)} {sc : Finset ℕ}
    {d : Z → (thr ℕ).Tr (Unit ⊕ Z)} {τ : Stage → Z}
    (sq : Square (poolEqRuns ℕ) Q J J' sc body d τ)
    (a : (.extra, share false) ∈ J) (b : (.count 0, share false) ∈ J) :
    τ .extra ≠ τ (.count 0) := by
  intro eq
  let D := sc ∪ names
  have sub : names ⊆ D := Finset.subset_union_right
  have e := start.mono sub
  have v := validity .extra
  have known := e.known (v.sup.mono (Finset.coe_subset.mpr sub))
  have sound := (v.valid Heap.w1 sub e (stopOk_empty _) (fits_one_iff.mp fits)).sound
  have h : (atStage .extra).pool.val 2 = some (run .extra, share false) := FMap.val_single_self _ _
  have same := infs_same_image_of_joinedBatches sq Finset.subset_union_left
    (supp_subset fun _ _ => rfl) (supp_subset fun _ _ => rfl)
    a b eq h known sound (JoinedBatches.of_forkFree J forkFree)
  have update : (atStage .extra).setThr 2 (run (.count 0)) (share false) = initial := one_setThr table ..
  obtain ⟨yes, no⟩ := separated D
  exact no (update ▸ same.mp yes)

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
