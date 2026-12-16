module

public import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Trees
public import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Probe

/-! # Only free first makes room for both cells simultaneously -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom Ref SepAlg SSA.Std Machine HeapInterference InhalePar
open scoped ProdAlg

local notation "M" => Model.Mt (model ℕ)
local notation "endTree" => (Tree.ret PUnit.unit : Code ℕ)

variable {k l : ℕ} {w : Heap ℕ} {D : Finset ℕ} {r : Code ℕ}

private theorem erased (hne : k ≠ l) : (hStart k l).erase l = Heap.single k (.num 0) :=
  Heap.erase_set (by simpa using hne.symm) _

/-- The two steps bind no names. Even an observer that already knows
both names can wait while the thread executes them. -/
theorem releases (hne : k ≠ l) (D : Finset ℕ) :
    (M).ReachesAv D (dropCell l (restore k endTree)) (hStart k l)
      (takeBack k (some 0) endTree) emp := by
  have sr := supp_restore (Finset.mem_singleton_self k) (done_support k)
  have d : (M).Step (Tree.op (freeA l)) (hStart k l) ∅ (Tree.ret PUnit.unit) (Heap.single k (.num 0)) :=
    step_free_iff.mpr ⟨by simp [hStart], rfl, (erased hne).symm⟩
  have t : (M).Step (dropCell l (restore k endTree)) (hStart k l) ∅ (restore k endTree)
      (Heap.single k (.num 0)) :=
    d.op_bind (fun π f _ => sr π f) (Finset.disjoint_empty_left _)
  have e : (M).Step (Tree.op (exhaleA .unit (family k (some 0)))) (Heap.single k (.num 0))
      ∅ (Tree.ret PUnit.unit) emp :=
    step_exhale_of Heap.w1 (determinate k (some 0)) (join_comm (join_emp _)) rfl
  have i := takeBack_support k (some 0) (done_support k)
  have b : (M).Step (restore k endTree) (Heap.single k (.num 0)) ∅ (takeBack k (some 0) endTree) emp :=
    e.op_bind (fun π f _ => i π f) (Finset.disjoint_empty_left _)
  obtain ⟨_, st⟩ := t.stepN
  obtain ⟨_, sb⟩ := b.stepN
  exact .step st (Finset.disjoint_empty_left _) (.step sb (Finset.disjoint_empty_left _) (.refl _ _ _))

/-- Each prefix retains at least one of the two cells. -/
theorem retains (hne : k ≠ l)
    (t : (M).Reaches (restore k (dropCell l endTree)) (hStart k l) r w) :
    k ∈ w.dom ∨ l ∈ w.dom := by
  cases t with
  | refl => exact .inr (by simp [hStart])
  | step e t =>
    obtain ⟨_, rfl, s⟩ := e.of_op_bind
    obtain ⟨_, rfl, j, _⟩ := exhale_step_state Heap.w1 (determinate k (some 0)) s
    rw [join_cancel j (join_start hne)] at t
    cases t with
    | refl => exact .inr (by simp)
    | step i t =>
      obtain ⟨_, rfl, s⟩ := i.of_op_bind
      rw [join_func (step_inhale_pt_iff.mp s).1 (join_start hne)] at t
      cases t with
      | refl => exact .inr (by simp [hStart])
      | step f t =>
        obtain ⟨_, rfl, s⟩ := f.of_op_bind
        rw [(step_free_iff.mp s).2.2, erased hne] at t
        cases t with
        | refl => exact .inl (by simp)
        | step bad _ => exact ((M).not_step_ret bad).elim

theorem supp_start (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l) : supp (hStart k l) ⊆ D := by
  rw [Heap.w1 _ _ _ (join_start hne)]
  simp [Heap.supp_single, Val.supp_num, Finset.insert_subset_iff, hk, hl]

/-- A move from the empty frame to one holding both cells distinguishes the orders. -/
theorem not_refNom (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l) :
    ¬ (M).RefNom D (dropCell l (restore k endTree)) (restore k (dropCell l endTree)) (hStart k l) := by
  intro ref
  have hs := (supp_supports (hStart k l)).mono (Finset.coe_subset.mpr (supp_start hk hl hne))
  obtain ⟨_, _, t, _, j⟩ :=
    reachable_room ref (Finset.Subset.refl D) hs (releases hne D) ⟨_, join_comm (join_emp _)⟩
  rcases retains hne t with a | b
  · exact Heap.not_mem_right j a (by simp [hStart])
  · exact Heap.not_mem_right j b (by simp [hStart])

end SSA.ContextsComparison.FreeGuard.Proofs
