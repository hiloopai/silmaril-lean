module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Std.ExtHashMap
open scoped List

theorem shift_inj {base : Location} {a b : Int} :
    base.shift a = base.shift b ↔ a = b := by
  simp [Location.shift]

theorem mem_range {base loc : Location} {size : Nat} :
    loc ∈ base.range size ↔ ∃ i : Nat, i < size ∧ loc = base.shift i := by
  simp [Location.range, List.mem_map, eq_comm]

theorem range_nodup (base : Location) (size : Nat) : (base.range size).Nodup := by
  exact List.nodup_range.map (fun i : Nat => base.shift i) fun a b different equal =>
    different (Int.ofNat_inj.mp (shift_inj.mp equal))

theorem inRange_iff {base loc : Location} {size : Nat} :
    base.inRange size loc = true ↔ loc ∈ base.range size := by
  rw [mem_range]
  simp only [Location.inRange, decide_eq_true_eq]
  constructor
  · rintro ⟨block, lower, upper⟩
    refine ⟨(loc.offset - base.offset).toNat, by omega, ?_⟩
    cases loc
    cases base
    simp_all [Location.shift]
    omega
  · rintro ⟨i, hi, rfl⟩
    simp only [Location.shift, true_and]
    omega

private theorem not_mem_range_succ {base loc : Location} {n : Nat} :
    loc ∉ base.range (n + 1) ↔ loc ∉ base.range n ∧ loc ≠ base.shift n := by
  simp [Location.range, List.range_succ, eq_comm]

private theorem last_not_mem_range (base : Location) (n : Nat) :
    base.shift n ∉ base.range n := by
  rintro covered
  obtain ⟨i, hi, eq⟩ := mem_range.mp covered
  exact (Nat.ne_of_gt hi) (Int.ofNat_inj.mp (shift_inj.mp eq))

private theorem alter_other {stacks : Stacks} {loc key : Location} {value : Option Stack}
    (different : loc ≠ key) : (stacks.alter loc fun _ => value)[key]? = stacks[key]? := by
  simp [getElem?_alter, different]

private theorem forEach_observations {base n act stacks after}
    (success : forEach base act n stacks = some after) :
    (∀ i : Nat, i < n → ∃ stack,
      stacks[base.shift i]? = some stack ∧ act stack = some (after[base.shift i]?)) ∧
    (∀ loc, loc ∉ base.range n → after[loc]? = stacks[loc]?) := by
  induction n generalizing stacks with
  | zero =>
    have same : stacks = after := Option.some.inj success
    subst after
    simp
  | succ n ih =>
    cases found : stacks[base.shift n]? with
    | none => simp [forEach, found] at success
    | some stack =>
      cases acted : act stack with
      | none => simp [forEach, found, acted] at success
      | some update =>
        simp only [forEach, found, acted, Option.bind_eq_bind, Option.bind] at success
        obtain ⟨inside, outside⟩ := ih success
        constructor
        · intro i hi
          by_cases eq : i = n
          · subst i
            refine ⟨stack, found, ?_⟩
            rw [outside _ (last_not_mem_range base n), getElem?_alter_self]
            exact acted
          · obtain ⟨old, lookup, action⟩ := inside i (by omega)
            rw [alter_other (fun same => eq (Int.ofNat_inj.mp (shift_inj.mp same.symm)))] at lookup
            exact ⟨old, lookup, action⟩
        · intro loc miss
          obtain ⟨miss, different⟩ := not_mem_range_succ.mp miss
          rw [outside _ miss, alter_other different.symm]

theorem forEach_succeeds_iff {base n act stacks} :
    (∃ after, forEach base act n stacks = some after) ↔
      ∀ i : Nat, i < n → ∃ stack update,
        stacks[base.shift i]? = some stack ∧ act stack = some update := by
  constructor
  · rintro ⟨after, success⟩ i hi
    obtain ⟨stack, found, acted⟩ := (forEach_observations success).1 i hi
    exact ⟨stack, after[base.shift i]?, found, acted⟩
  · induction n generalizing stacks with
    | zero => intro _; exact ⟨stacks, rfl⟩
    | succ n ih =>
      intro valid
      obtain ⟨stack, update, found, acted⟩ := valid n (Nat.lt_succ_self n)
      simp only [forEach, found, acted, Option.bind_eq_bind, Option.bind]
      apply ih
      intro i hi
      rw [alter_other (fun same => (Nat.ne_of_lt hi) (Int.ofNat_inj.mp (shift_inj.mp same.symm)))]
      exact valid i (Nat.lt_succ_of_lt hi)

theorem forEach_eq_some_iff {base n act stacks after} :
    forEach base act n stacks = some after ↔
      (∀ i : Nat, i < n → ∃ stack,
        stacks[base.shift i]? = some stack ∧ act stack = some (after[base.shift i]?)) ∧
      (∀ loc, loc ∉ base.range n → after[loc]? = stacks[loc]?) := by
  constructor
  · exact forEach_observations
  · rintro ⟨inside, outside⟩
    obtain ⟨result, success⟩ := forEach_succeeds_iff.mpr fun i hi => by
      obtain ⟨stack, found, acted⟩ := inside i hi
      exact ⟨stack, after[base.shift i]?, found, acted⟩
    have ⟨inside', outside'⟩ := forEach_observations success
    have same : result = after := by
      apply ext_getElem?
      intro loc
      by_cases covered : loc ∈ base.range n
      · obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
        obtain ⟨stack, found, acted⟩ := inside i hi
        obtain ⟨stack', found', acted'⟩ := inside' i hi
        have eq : stack = stack' := Option.some.inj (found.symm.trans found')
        rw [eq, acted'] at acted
        exact Option.some.inj acted
      · rw [outside' _ covered, outside _ covered]
    simpa only [same] using success

private theorem access_update_iff {stack access tag calls update} :
    (access1 stack access tag calls).map (fun outcome => some outcome.2) = some update ↔
      ∃ index result, update = some result ∧ AccessRel stack access tag calls index result := by
  simp only [Option.map_eq_some_iff, Prod.exists, access1_eq_some_iff,
    eq_comm (a := some _), and_comm]

/-- The abstract stack guard and exact relative observation for every offset. -/
theorem memoryAccess_eq_some_iff {stacks base size access tag calls after} :
    memoryAccess stacks base size access tag calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack index result,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
        AccessRel stack access tag calls index result) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) := by
  simp only [memoryAccess, forEach_eq_some_iff, access_update_iff, ← exists_and_left]

theorem memoryAccess_succeeds_iff {stacks base size access tag calls} :
    (∃ after, memoryAccess stacks base size access tag calls = some after) ↔
      ∀ i : Nat, i < size → ∃ stack index result,
        stacks[base.shift i]? = some stack ∧ AccessRel stack access tag calls index result := by
  simp only [memoryAccess, forEach_succeeds_iff, access_update_iff]
  constructor
  · intro valid i hi
    obtain ⟨stack, _, found, index, result, _, guard⟩ := valid i hi
    exact ⟨stack, index, result, found, guard⟩
  · intro valid i hi
    obtain ⟨stack, index, result, found, guard⟩ := valid i hi
    exact ⟨stack, some result, found, index, result, rfl, guard⟩

theorem memoryAccess_preserves_protected {stacks base size access tag calls after}
    (success : memoryAccess stacks base size access tag calls = some after) (loc : Location) :
    after[loc]?.map (List.filter (Item.isProtected calls)) =
      stacks[loc]?.map (List.filter (Item.isProtected calls)) := by
  obtain ⟨inside, outside⟩ := memoryAccess_eq_some_iff.mp success
  by_cases covered : loc ∈ base.range size
  · obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
    obtain ⟨stack, index, result, found, updated, rel⟩ := inside i hi
    have kept := access1_preserves_protected (access1_eq_some_iff.mpr rel)
    simp [found, updated, kept]
  · rw [outside _ covered]

theorem access_stack_metadata {stack access tag calls index result}
    (rel : AccessRel stack access tag calls index result) :
    result ≠ [] ∧
      result.map (fun item => (item.tag, item.protector)) <+
        stack.map (fun item => (item.tag, item.protector)) := by
  obtain ⟨above, grantor, below, ⟨rfl, _⟩, _, guard⟩ := rel
  cases access with
  | read =>
    obtain ⟨_, rfl⟩ := guard
    let metadata := fun item : Item => (item.tag, item.protector)
    have same : (above.map Item.afterRead).map metadata = above.map metadata := by
      rw [List.map_map]
      apply List.map_congr_left
      intro item _
      by_cases unique : item.permission = .unique <;>
        simp [metadata, Item.afterRead, unique]
    change _ ∧ List.map metadata _ <+ List.map metadata _
    simp [same]
  | write =>
    obtain ⟨removed, kept, split, _, rfl⟩ := guard
    have parts : above = removed ++ kept := by
      cases permission : grantor.permission with
      | unique =>
        simp only [permission, WriteSplit] at split
        simp [split.1, split.2]
      | sharedRW => exact (show WriteSplit .sharedRW above removed kept from permission ▸ split).1
      | sharedRO | disabled => simp [permission, WriteSplit] at split
    have sub : (kept ++ grantor :: below) <+ (above ++ grantor :: below) := by
      rw [parts, List.append_assoc]
      exact List.sublist_append_right _ _
    refine ⟨by simp, ?_⟩
    exact sub.map _

theorem memoryAccess_stack_invariants {stacks base size access tag calls after} {loc : Location} {result : Stack}
    (success : memoryAccess stacks base size access tag calls = some after)
    (lookup : after[loc]? = some result) :
    ∃ stack, stacks[loc]? = some stack ∧ (stack ≠ [] → result ≠ []) ∧
      taggedIds result <+ taggedIds stack := by
  obtain ⟨inside, outside⟩ := memoryAccess_eq_some_iff.mp success
  by_cases covered : loc ∈ base.range size
  · obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
    obtain ⟨stack, index, updated, found, looked, rel⟩ := inside i hi
    have same : updated = result := Option.some.inj (looked.symm.trans lookup)
    subst updated
    obtain ⟨nonempty, metadata⟩ := access_stack_metadata rel
    have tags : result.map Item.tag <+ stack.map Item.tag := by
      simpa only [List.map_map, Function.comp_def] using metadata.map Prod.fst
    exact ⟨stack, found, fun _ => nonempty, tags.filterMap _⟩
  · rw [outside _ covered] at lookup
    exact ⟨result, lookup, id, List.Sublist.refl _⟩

theorem memoryDeallocated_eq_some_iff {stacks base size tag calls after} :
    memoryDeallocated stacks base size tag calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = none ∧
          (∃ item ∈ stack, item.matches .write tag = true) ∧
          stack.filter (Item.isProtected calls) = []) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) := by
  have update_iff (stack : Stack) (update : Option Stack) :
      (dealloc1 stack tag calls).map (fun _ => none) = some update ↔
        update = none ∧ (∃ item ∈ stack, item.matches .write tag = true) ∧
          stack.filter (Item.isProtected calls) = [] := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨⟩, guard, rfl⟩
      exact ⟨rfl, dealloc1_eq_some_iff.mp guard⟩
    · rintro ⟨rfl, guard⟩
      exact ⟨(), dealloc1_eq_some_iff.mpr guard, rfl⟩
  simp only [memoryDeallocated, forEach_eq_some_iff, update_iff]

theorem reborrowRange_eq_some_iff {stacks base size parent item calls after} :
    reborrowRange stacks base size parent item calls = some after ↔
      (∀ i : Nat, i < size → ∃ stack result,
        stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
          GrantRel stack parent item calls result) ∧
      (∀ loc, loc ∉ base.range size → after[loc]? = stacks[loc]?) := by
  simp only [reborrowRange, forEach_eq_some_iff, Option.map_eq_some_iff, grant_eq_some_iff,
    and_comm (a := GrantRel _ _ _ _ _), eq_comm (a := some _), ← exists_and_left]

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
