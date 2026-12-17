module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTurns
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start

/-!
# What a genuine square can erase in the two-thread example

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
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open Child

variable {Z : Type} [Nominal ℕ Z] {Q : Set (Unit × Owned)}
  {J : Set (Input ℕ × Owned)} {J' : Set (Z × Owned)} {sc D : Finset ℕ}
  {d : Z → (thr ℕ).Tr (Unit ⊕ Z)} {τ : Input ℕ → Z} {x : Input ℕ} {p : Owned}

theorem child_unif (sq : Square (poolEqRuns ℕ) Q J J' sc source d τ)
    (base : sc ⊆ D) (arg : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns ℕ).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger source x) (Tree.dagger d (τ x)) p := by
  rcases alternative equivariantD16 noInventD16 Heap.w1 localActD16 finiteOutcomes sq base
    (supports_ret_selfD16 (supports_iff_supp.mpr arg)) mem with yes | ⟨_, ⟨_, u, _, i, j, w⟩, _⟩
  · exact yes
  have e : erase (FinPerm.swap i j • u) = erase u := by cases u <;> rfl
  have test := w.marked
  rw [same_tree u, same_tree (FinPerm.swap i j • u), e] at test
  obtain ⟨_, _, _, _, _, _, _, _, _, _, yes, no⟩ := test
  exact (no yes).elim

private theorem child_extra (sub : names ⊆ D) : system.Inf (D, entry .extra, .wait) := by
  have yes := (replay named word).inf rfl child_unlimited
  have rel : MoreRel observer names D (names, entry .extra, .wait) (D, entry .extra, .wait) := by
    refine ⟨subset_rfl, start.known (valid_entry _).sup, 1, fun _ _ => rfl, ?_⟩
    have same := FinPerm.map_eq_of_fixes (π := (1 : FinPerm ℕ)) (B := names) (fun _ _ => rfl)
    simp only [one_smul, same, Finset.union_eq_right.mpr sub]
  exact (more_sim Heap.w1 (Ref.Model.mt_equivariant equivariantD16) (thr ℕ).sem_smul named D).inf rel yes

theorem child_distinct_images (sq : Square (poolEqRuns ℕ) Q J J' sc source d τ)
    (a : (.inl .extra, share false) ∈ J) (b : (.inl (.count 0), share false) ∈ J) :
    τ (.inl .extra) ≠ τ (.inl (.count 0)) := by
  intro eq
  let D := sc ∪ names
  have sub : names ⊆ D := Finset.subset_union_right
  have st := start.mono sub
  have atInput : ∀ s, (.inl s, share false) ∈ J →
      EquivRet (model ℕ).Mt (thr ℕ).sem D (Tree.dagger target (.inl s))
        (Tree.dagger d (τ (.inl s))) (share false) := by
    intro s hs
    have cmp := child_unif sq (D := D) (x := .inl s) Finset.subset_union_left (supp_subset fun _ _ => rfl)
      ⟨hs, st.part⟩
    rw [same_tree] at cmp
    exact cmp.2.2
  have left := (atInput .extra a).1
  have right := (atInput (.count 0) b).2
  rw [eq] at left
  have win := left.shows.infs observer D _ _ _ _ subset_rfl st (stopOk_empty _) (fits_one_iff.mp fits)
    (child_extra sub)
  exact child_no_infs D (right.shows.infs observer D _ _ _ _ subset_rfl st (stopOk_empty _)
    (fits_one_iff.mp fits) win)

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
