module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem findGranting_eq_some_iff {stack access tag above grantor below} :
    findGranting access tag stack = some (above, grantor, below) ↔
      FirstGrant stack access tag above grantor below := by
  induction stack generalizing above grantor below with
  | nil => simp [findGranting, FirstGrant]
  | cons head tail ih =>
    cases hit : head.matches access tag <;> cases above <;>
      simp [findGranting, FirstGrant, hit, Prod.exists, ih] <;> grind

private theorem findGranting_exists_iff {stack access tag} :
    (∃ found, findGranting access tag stack = some found) ↔
      ∃ item ∈ stack, item.matches access tag = true := by
  induction stack with
  | nil => simp [findGranting]
  | cons head tail ih =>
    cases hit : head.matches access tag with
    | true => simp [findGranting, hit]
    | false =>
      cases found : findGranting access tag tail <;> simp_all [findGranting]

private theorem while_split_iff {p : Item → Bool} {xs kept rest : Stack} :
    xs.takeWhile p = kept ∧ xs.dropWhile p = rest ↔
      xs = kept ++ rest ∧ (∀ item ∈ kept, p item = true) ∧
        (rest = [] ∨ ∃ head tail, rest = head :: tail ∧ p head = false) := by
  constructor
  · rintro ⟨hk, hr⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hk, ← hr, List.takeWhile_append_dropWhile]
    · rw [← hk, ← List.all_eq_true]
      exact List.all_takeWhile
    · cases rest with
      | nil => exact Or.inl rfl
      | cons head tail =>
        have h := List.head?_dropWhile_not p xs
        rw [hr] at h
        exact Or.inr ⟨head, tail, rfl, h⟩
  · rintro ⟨rfl, hk, rfl | ⟨head, tail, rfl, hh⟩⟩
    · have take := List.takeWhile_append_of_pos (l₂ := []) hk
      have drop := List.dropWhile_append_of_pos (l₂ := []) hk
      simpa using And.intro take drop
    · simp [List.takeWhile_append_of_pos hk, List.dropWhile_append_of_pos hk, hh]

theorem splitWrite_eq_some_iff {permission above removed kept} :
    splitWrite permission above = some (removed, kept) ↔
      WriteSplit permission above removed kept := by
  cases permission with
  | unique => simp [splitWrite, WriteSplit]
  | sharedRO => simp [splitWrite, WriteSplit]
  | disabled => simp [splitWrite, WriteSplit]
  | sharedRW =>
    let compatible := fun item : Item => decide (item.permission = .sharedRW)
    change some (((above.reverse).dropWhile compatible).reverse,
      ((above.reverse).takeWhile compatible).reverse) = some (removed, kept) ↔ _
    rw [Option.some.injEq, Prod.mk.injEq, and_comm]
    have revEq {xs ys : Stack} : xs.reverse = ys ↔ xs = ys.reverse := by
      constructor <;> intro h <;> simpa using congrArg List.reverse h
    rw [revEq, revEq, while_split_iff]
    unfold WriteSplit
    constructor
    · rintro ⟨h, allKept, empty | ⟨boundary, earlier, cut, incompatible⟩⟩
      · refine ⟨?_, ?_, Or.inl (by simpa using congrArg List.reverse empty)⟩
        · simpa using congrArg List.reverse h
        · simpa [compatible] using allKept
      · refine ⟨?_, ?_, Or.inr ⟨earlier.reverse, boundary, ?_, ?_⟩⟩
        · simpa using congrArg List.reverse h
        · simpa [compatible] using allKept
        · simpa using congrArg List.reverse cut
        · simpa [compatible] using incompatible
    · rintro ⟨rfl, allKept, rfl | ⟨earlier, boundary, rfl, incompatible⟩⟩
      · exact ⟨by simp, by simpa [compatible] using allKept, Or.inl rfl⟩
      · exact ⟨by simp, by simpa [compatible] using allKept,
          Or.inr ⟨boundary, earlier.reverse, by simp, by simpa [compatible]⟩⟩

private theorem guarded_some_iff {α : Type} {reject : Bool} {a b : α} :
    (if reject then none else some a) = some b ↔ reject = false ∧ b = a := by
  cases reject <;> simp [eq_comm]

theorem access1_eq_some_iff {stack access tag calls index result} :
    access1 stack access tag calls = some (index, result) ↔
      AccessRel stack access tag calls index result := by
  cases access <;>
    simp only [access1, AccessRel, bind, Option.bind_eq_some_iff, Prod.exists,
      findGranting_eq_some_iff, splitWrite_eq_some_iff, guarded_some_iff, Prod.mk.injEq] <;>
    apply exists_congr <;> intro above <;> apply exists_congr <;> intro grantor <;>
    apply exists_congr <;> intro below <;> rw [and_congr_right_iff] <;> intro _
  · simp only [List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and,
      Bool.not_eq_true]
    exact and_left_comm
  · simp only [List.any_eq_false, Bool.not_eq_true]
    constructor
    · rintro ⟨removed, kept, cut, allowed, rfl, rfl⟩
      exact ⟨rfl, removed, kept, cut, allowed, rfl⟩
    · rintro ⟨rfl, removed, kept, cut, allowed, rfl⟩
      exact ⟨removed, kept, cut, allowed, rfl, rfl⟩

theorem dealloc1_eq_some_iff {stack tag calls} :
    dealloc1 stack tag calls = some () ↔
      (∃ item ∈ stack, item.matches .write tag = true) ∧
      stack.filter (Item.isProtected calls) = [] := by
  simp only [dealloc1, bind, Option.bind_eq_some_iff, guarded_some_iff, and_true,
    List.filter_eq_nil_iff, List.any_eq_false, ← findGranting_exists_iff]
  exact exists_and_right

private theorem filter_afterRead {above : Stack} {calls : ActiveCalls}
    (allowed : ∀ item ∈ above, item.permission = .unique → item.isProtected calls = false) :
    (above.map Item.afterRead).filter (Item.isProtected calls) =
      above.filter (Item.isProtected calls) := by
  induction above with
  | nil => rfl
  | cons item rest ih =>
    have tail := ih (fun it mem => allowed it (List.mem_cons_of_mem item mem))
    by_cases h : item.permission = .unique
    · have inactive := allowed item List.mem_cons_self h
      have stillInactive : (Item.afterRead item).isProtected calls = false := by
        simpa [Item.afterRead, h, Item.isProtected] using inactive
      simp [inactive, stillInactive, tail]
    · simp [List.filter_cons, Item.afterRead, h, tail]

theorem access1_preserves_protected {stack access tag calls index result}
    (success : access1 stack access tag calls = some (index, result)) :
    result.filter (Item.isProtected calls) = stack.filter (Item.isProtected calls) := by
  obtain ⟨above, grantor, below, ⟨rfl, _, _⟩, rfl, effect⟩ :=
    access1_eq_some_iff.mp success
  cases access with
  | read =>
    obtain ⟨allowed, rfl⟩ := effect
    rw [List.filter_append, List.filter_append, filter_afterRead allowed]
  | write =>
    obtain ⟨removed, kept, cut, allowed, rfl⟩ := effect
    have split : above = removed ++ kept := by
      cases h : grantor.permission <;> simp [WriteSplit, h] at cut <;> simp_all
    have noActive : removed.filter (Item.isProtected calls) = [] := by
      simpa using allowed
    simp [split, noActive]

theorem grant_eq_some_iff {stack parent item calls result} :
    grant stack parent item calls = some result ↔ GrantRel stack parent item calls result := by
  by_cases permission : item.permission = .sharedRW
  · simp only [grant, GrantRel, permission, ite_eq_left, bind, pure, Option.bind_eq_some_iff,
      Prod.exists, findGranting_eq_some_iff, splitWrite_eq_some_iff, Option.some.injEq]
    grind
  · simp only [grant, GrantRel, permission, ite_false, bind, pure, Option.bind_eq_some_iff,
      Prod.exists, access1_eq_some_iff, Option.some.injEq]
    grind

theorem retag1_eq_some_iff {stack nextTag calls currentCall parent kind pointer frozen result} :
    retag1 stack nextTag calls currentCall parent kind pointer frozen = some result ↔
      match retagPlan nextTag currentCall kind pointer with
      | none => result = (parent, stack, nextTag)
      | some (newTag, refKind, protector) =>
        ∃ after, GrantRel stack parent ⟨refKind.permission frozen, newTag, protector⟩ calls after ∧
          result = (newTag, after, nextTag + 1) := by
  cases plan : retagPlan nextTag currentCall kind pointer with
  | none => simpa [retag1, plan] using (eq_comm (a := (parent, stack, nextTag)) (b := result))
  | some planned =>
    obtain ⟨newTag, refKind, protector⟩ := planned
    simp only [retag1, plan, bind, pure, reborrow1, Option.bind_eq_some_iff,
      grant_eq_some_iff, Option.some.injEq]
    grind

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
