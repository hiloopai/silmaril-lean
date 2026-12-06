module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order

open Preexec CorePreexec

theorem sublistProof (t : Tree) : List.Sublist t.plan.positive t.plan.ids := by
  induction t with
  | silent => exact .slnil
  | leaf i b => cases b <;> simp [Tree.plan]
  | join _ _ hl hr => exact hl.append hr
  | seq mode _ _ _ _ hl hr =>
    cases mode
    · exact hl.append hr
    · exact (List.Sublist.refl _).append hr

theorem writesProof (t : Tree) (i : ActionId) : i ∈ t.plan.positive ↔ i ∈ t.positiveWrites := by
  induction t with
  | silent => rfl
  | leaf i b => rfl
  | join l r hl hr => simp [Tree.plan, Tree.positiveWrites, hl, hr]
  | seq mode _ _ l r hl hr =>
    cases mode
    · simp [Tree.plan, Tree.positiveWrites, hl, hr]
    · have sub : i ∈ l.positiveWrites → i ∈ l.plan.ids := fun h => (sublistProof l).subset (hl.mpr h)
      simp only [Tree.plan, Tree.positiveWrites, List.mem_append, ← hr]
      exact ⟨fun h => h.elim Or.inr (fun h => Or.inl (Or.inr h)),
        fun h => h.elim (fun h => h.elim (fun h => Or.inl (sub h)) Or.inr) Or.inl⟩

private theorem filterProof {xs ys : List ActionId} (sub : List.Sublist xs ys) (nd : ys.Nodup)
    (f : ActionId → Bool) (h : ∀ i ∈ ys, f i = true ↔ i ∈ xs) : ys.filter f = xs := by
  induction sub with
  | slnil => rfl
  | cons i sub ih =>
    simp only [List.nodup_cons] at nd
    have hn : f i = false := Bool.eq_false_iff.mpr (fun hp => nd.1 (sub.subset ((h i (by simp)).mp hp)))
    simp [hn, ih nd.2 (fun j hj => h j (List.mem_cons_of_mem _ hj))]
  | cons_cons i sub ih =>
    simp only [List.nodup_cons] at nd
    have hp := (h i (by simp)).mpr (by simp)
    have h' (j : ActionId) (hj : j ∈ _) := h j (List.mem_cons_of_mem i hj)
    simp only [List.filter_cons, hp, ite_true, List.cons.injEq, true_and]
    apply ih nd.2
    intro j hj
    have ne : j ≠ i := fun eq => nd.1 (eq ▸ hj)
    simpa [ne] using h' j hj

theorem effectiveProof (t : Tree) (nd : t.plan.ids.Nodup) :
    t.plan.ids.filter (fun i => t.positiveWrites.contains i) = t.plan.positive := by
  exact filterProof (sublistProof t) nd _ (fun i _ => (List.contains_iff_mem).trans (writesProof t i).symm)

theorem planEndpointsProof (t : Tree) (a b : ActionId) (h : (a,b) ∈ t.plan.po) :
    a ∈ t.plan.ids ∧ b ∈ t.plan.ids := by
  have memCartesian (xs ys : List ActionId) : (a,b) ∈ cartesian xs ys ↔ a ∈ xs ∧ b ∈ ys := by
    simp [cartesian]
  induction t with
  | silent => simp [Tree.plan] at h
  | leaf => simp [Tree.plan] at h
  | join l r hl hr => simp only [Tree.plan,List.mem_append] at h ⊢; grind
  | seq mode _ _ l r hl hr =>
    have sub := (sublistProof l).subset
    cases mode <;> simp only [Tree.plan,List.mem_append,memCartesian] at h ⊢ <;> grind

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order
