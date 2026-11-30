module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Std.ExtHashMap

private theorem mask_append (first later : List FreezeRun) :
    FreezeRun.mask (first ++ later) = FreezeRun.mask first ++ FreezeRun.mask later :=
  List.flatMap_append

mutual
  private theorem visitFreeze_size (pending : Nat) (ty : PointeeType) :
      (FreezeRun.mask (ty.visitFreeze pending).1).length + (ty.visitFreeze pending).2 =
        pending + ty.size := by
    cases ty with
    | fixedSize | reference => simp [PointeeType.visitFreeze, PointeeType.size, FreezeRun.mask]
    | unsafeCell =>
        simp [PointeeType.visitFreeze, PointeeType.size, FreezeRun.unsafeRuns, FreezeRun.mask]
    | union fields =>
        by_cases frozen : (PointeeType.union fields).isFreeze = true <;>
          simp [PointeeType.visitFreeze, frozen, FreezeRun.unsafeRuns, FreezeRun.mask]
    | product fields =>
        by_cases frozen : (PointeeType.product fields).isFreeze = true
        · simp [PointeeType.visitFreeze, frozen, FreezeRun.mask]
        · simpa [PointeeType.visitFreeze, frozen, PointeeType.size] using visitFields_size pending fields
    | sum variants =>
        by_cases frozen : (PointeeType.sum variants).isFreeze = true <;>
          simp [PointeeType.visitFreeze, frozen, FreezeRun.unsafeRuns, FreezeRun.mask]
  termination_by structural ty

  private theorem visitFields_size (pending : Nat) (fields : List PointeeType) :
      (FreezeRun.mask (PointeeType.visitFields pending fields).1).length +
        (PointeeType.visitFields pending fields).2 = pending + PointeeType.productSize fields := by
    cases fields with
    | nil => simp [PointeeType.visitFields, PointeeType.productSize, FreezeRun.mask]
    | cons ty rest =>
        have first := visitFreeze_size pending ty
        have later := visitFields_size (ty.visitFreeze pending).2 rest
        simp only [PointeeType.visitFields, PointeeType.productSize, mask_append, List.length_append]
        omega
  termination_by structural fields
end

theorem freezeRuns_size (ty : PointeeType) : (FreezeRun.mask ty.freezeRuns).length = ty.size := by
  have visit := visitFreeze_size 0 ty
  simpa [PointeeType.freezeRuns, mask_append, FreezeRun.mask] using visit

theorem reborrowRuns_size (ty : PointeeType) (kind : ReborrowKind) :
    (FreezeRun.mask (ty.reborrowRuns kind)).length = ty.size := by
  cases kind with
  | rawRef mutable =>
      cases mutable
      · exact freezeRuns_size ty
      · simp [PointeeType.reborrowRuns, FreezeRun.mask]
  | sharedRef => exact freezeRuns_size ty
  | uniqueRef => simp [PointeeType.reborrowRuns, FreezeRun.mask]

private theorem shift_shift (base : Location) (n i : Nat) :
    (base.shift n).shift i = base.shift (n + i : Nat) := by
  simp [Location.shift, Int.natCast_add, Int.add_assoc]

private theorem range_split (base loc : Location) (n m : Nat) :
    loc ∈ base.range (n + m) ↔ loc ∈ base.range n ∨ loc ∈ (base.shift n).range m := by
  simp only [mem_range, shift_shift]
  constructor
  · rintro ⟨i, bound, rfl⟩
    by_cases before : i < n
    · exact .inl ⟨i, before, rfl⟩
    · exact .inr ⟨i - n, by omega, by rw [Nat.add_sub_of_le (by omega : n ≤ i)]⟩
  · rintro (⟨i, bound, rfl⟩ | ⟨i, bound, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨n + i, by omega, rfl⟩

private theorem shift_mem_range (base : Location) {i n : Nat} (bound : i < n) :
    base.shift i ∈ base.range n :=
  mem_range.mpr ⟨i, bound, rfl⟩

private theorem shift_not_mem_range (base : Location) {i n : Nat} (bound : n ≤ i) :
    base.shift i ∉ base.range n := by
  rintro mem
  obtain ⟨j, jlt, same⟩ := mem_range.mp mem
  have eq := Int.ofNat_inj.mp (shift_inj.mp same)
  omega

private theorem first_not_in_second {base loc : Location} {n m : Nat}
    (covered : loc ∈ base.range n) : loc ∉ (base.shift n).range m := by
  obtain ⟨i, bound, rfl⟩ := mem_range.mp covered
  rintro covered
  obtain ⟨j, _, eq⟩ := mem_range.mp covered
  rw [shift_shift] at eq
  have same := Int.ofNat_inj.mp (shift_inj.mp eq)
  omega

private theorem reborrowPointwise_append
    {stacks after : Stacks} {base first later parent newTag kind protector calls} :
    ReborrowPointwise stacks after base (first ++ later) parent newTag kind protector calls ↔
      ∃ middle : Stacks,
        ReborrowPointwise stacks middle base first parent newTag kind protector calls ∧
        ReborrowPointwise middle after (base.shift first.length) later parent newTag kind protector calls := by
  constructor
  · rintro ⟨inside, outside⟩
    let middle := (stacks.filter fun loc _ => !base.inRange first.length loc) ∪
      (after.filter fun loc _ => base.inRange first.length loc)
    have middle_lookup (loc : Location) :
        middle[loc]? = if loc ∈ base.range first.length then after[loc]? else stacks[loc]? := by
      by_cases covered : loc ∈ base.range first.length
      · cases lookup : after[loc]? <;>
          simp [middle, covered, inRange_iff.mpr covered, getElem?_union, lookup]
      · have notIn : base.inRange first.length loc = false := by
          cases val : base.inRange first.length loc
          · rfl
          · exact (covered (inRange_iff.mp val)).elim
        cases lookup : stacks[loc]? <;> simp [middle, covered, notIn, getElem?_union, lookup]
    refine ⟨middle, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      simpa [List.getElem?_append_left hi, middle_lookup, shift_mem_range base hi] using
        inside i (by simp; omega)
    · intro loc miss
      simp [middle_lookup, miss]
    · intro i hi
      have lower : first.length ≤ first.length + i := by omega
      have lookup := inside (first.length + i) (by simp; omega)
      rw [shift_shift, middle_lookup, ite_eq_right (shift_not_mem_range base lower)]
      simpa [List.getElem?_append_right lower] using lookup
    · intro loc miss
      by_cases covered : loc ∈ base.range first.length
      · simp [middle_lookup, covered]
      · have neither : loc ∉ base.range (first ++ later).length := by
          simp [range_split, covered, miss]
        simpa [middle_lookup, covered] using outside loc neither
  · rintro ⟨middle, ⟨firstIn, firstOut⟩, ⟨laterIn, laterOut⟩⟩
    constructor
    · intro i hi
      by_cases before : i < first.length
      · have miss := first_not_in_second (m := later.length) (shift_mem_range base before)
        simpa [List.getElem?_append_left before, laterOut _ miss] using firstIn i before
      · have lower : first.length ≤ i := by omega
        have sub := laterIn (i - first.length) (by simp at hi; omega)
        rw [shift_shift, Nat.add_sub_of_le lower,
          firstOut _ (shift_not_mem_range base lower)] at sub
        simpa [List.getElem?_append_right lower] using sub
    · intro loc miss
      simp only [List.length_append, range_split, not_or] at miss
      rw [laterOut _ miss.2, firstOut _ miss.1]

private theorem reborrow_one_run {stacks base size frozen parent newTag kind protector calls after} :
    reborrowRange stacks base size parent ⟨kind.permission frozen, newTag, protector⟩ calls = some after ↔
      ReborrowPointwise stacks after base (List.replicate size frozen) parent newTag kind protector calls := by
  simp only [reborrowRange_eq_some_iff, ReborrowPointwise, List.length_replicate]
  exact and_congr_left' (forall_congr' fun i => forall_congr' fun hi => by simp [hi])

private theorem reborrow_runs {runs stacks after base parent newTag kind protector calls} :
    applyFreezeRuns (fun a loc size frozen =>
      reborrowRange a loc size parent ⟨kind.permission frozen, newTag, protector⟩ calls)
        runs base stacks = some after ↔
      ReborrowPointwise stacks after base (FreezeRun.mask runs) parent newTag kind protector calls := by
  induction runs generalizing stacks base with
  | nil =>
      simp only [applyFreezeRuns, Option.some.injEq, ReborrowPointwise, FreezeRun.mask,
        List.flatMap_nil, List.length_nil, Nat.not_lt_zero, false_implies, implies_true,
        Location.range, List.range_zero, List.map_nil, List.not_mem_nil, not_false_eq_true,
        true_implies, true_and]
      exact ⟨fun h loc => h ▸ rfl, fun h => ext_getElem? fun loc => (h loc).symm⟩
  | cons run rest ih =>
      simp only [applyFreezeRuns, Option.bind_eq_bind, Option.bind_eq_some_iff,
        FreezeRun.mask, List.flatMap_cons, reborrowPointwise_append, ← reborrow_one_run,
        List.length_replicate, ih]

theorem reborrowTyped_eq_some_iff {stacks base ty parent newTag kind protector calls after} :
    reborrowTyped stacks base ty parent newTag kind protector calls = some after ↔
      ReborrowPointwise stacks after base (FreezeRun.mask (ty.reborrowRuns kind))
        parent newTag kind protector calls :=
  reborrow_runs

private theorem reborrow_runs_succeeds {runs stacks base parent newTag protector calls}
    {kind : ReborrowKind}
    (valid : ∀ i : Nat, i < (FreezeRun.mask runs).length → ∃ stack result,
      stacks[base.shift i]? = some stack ∧
        GrantRel stack parent ⟨kind.permission ((FreezeRun.mask runs)[i]?.getD true), newTag, protector⟩
          calls result) :
    ∃ after, applyFreezeRuns (fun a loc size frozen =>
      reborrowRange a loc size parent ⟨kind.permission frozen, newTag, protector⟩ calls)
      runs base stacks = some after := by
  induction runs generalizing base stacks with
  | nil => exact ⟨stacks, rfl⟩
  | cons run rest ih =>
    let front := List.replicate run.size run.frozen
    let back := FreezeRun.mask rest
    change ∀ i : Nat, i < (front ++ back).length → ∃ stack result,
      stacks[base.shift i]? = some stack ∧
        GrantRel stack parent ⟨kind.permission ((front ++ back)[i]?.getD true), newTag, protector⟩
          calls result at valid
    obtain ⟨middle, first⟩ : ∃ middle, reborrowRange stacks base run.size parent
        ⟨kind.permission run.frozen, newTag, protector⟩ calls = some middle := by
      apply forEach_succeeds_iff.mpr
      intro i hi
      have inFront : i < front.length := by simpa [front] using hi
      obtain ⟨stack, result, found, grant⟩ := valid i (by simp; omega)
      simp only [List.getElem?_append_left inFront, front,
        List.getElem?_replicate_of_lt hi, Option.getD_some] at grant
      exact ⟨stack, some result, found, by simp [grant_eq_some_iff.mpr grant]⟩
    have frame := (reborrowRange_eq_some_iff.mp first).2
    obtain ⟨after, later⟩ := ih (base := base.shift run.size) (stacks := middle) fun i hi => by
      have lower : run.size ≤ run.size + i := by omega
      have fromFront : front.length ≤ run.size + i := by simp [front]
      have grant := valid (run.size + i) (by simpa [front, back] using hi)
      rw [shift_shift, frame _ (shift_not_mem_range base lower)]
      simpa [List.getElem?_append_right fromFront, front] using grant
    exact ⟨after, by simpa [applyFreezeRuns, first] using later⟩

theorem reborrowTyped_succeeds_iff {stacks base ty parent newTag kind protector calls} :
    (∃ after, reborrowTyped stacks base ty parent newTag kind protector calls = some after) ↔
      ∀ i : Nat, i < ty.size → ∃ stack result,
        stacks[base.shift i]? = some stack ∧
          GrantRel stack parent
            ⟨kind.permission ((FreezeRun.mask (ty.reborrowRuns kind))[i]?.getD true), newTag, protector⟩
            calls result := by
  constructor
  · rintro ⟨after, success⟩ i hi
    obtain ⟨stack, result, found, _, grant⟩ :=
      (reborrowTyped_eq_some_iff.mp success).1 i (by rwa [reborrowRuns_size])
    exact ⟨stack, result, found, grant⟩
  · intro valid
    apply reborrow_runs_succeeds (runs := ty.reborrowRuns kind)
    rwa [reborrowRuns_size]

theorem reborrowTyped_zero {stacks base ty parent newTag kind protector calls} (zero : ty.size = 0) :
    reborrowTyped stacks base ty parent newTag kind protector calls = some stacks := by
  apply reborrowTyped_eq_some_iff.mpr
  simp [ReborrowPointwise, reborrowRuns_size, zero]

theorem retagTyped_eq_some_iff {stacks nextTag calls currentCall base parent kind pointer ty
    tag after counter} :
    retagTyped stacks nextTag calls currentCall base parent kind pointer ty = some (tag, after, counter) ↔
      match retagPlan nextTag currentCall kind pointer with
      | none => (tag, after, counter) = (parent, stacks, nextTag)
      | some (newTag, refKind, protector) =>
        if ty.size = 0 then (tag, after, counter) = (parent, stacks, nextTag)
        else tag = newTag ∧ counter = nextTag + 1 ∧
          ReborrowPointwise stacks after base (FreezeRun.mask (ty.reborrowRuns refKind))
            parent newTag refKind protector calls := by
  cases plan : retagPlan nextTag currentCall kind pointer with
  | none => simp [retagTyped, plan, eq_comm]
  | some qualification =>
    obtain ⟨newTag, refKind, protector⟩ := qualification
    by_cases zero : ty.size = 0
    · simp [retagTyped, plan, zero, eq_comm]
    · simp only [retagTyped, plan, zero, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq, reborrowTyped_eq_some_iff]
      constructor
      · rintro ⟨result, rel, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rel⟩
      · rintro ⟨rfl, rfl, rel⟩
        exact ⟨after, rel, rfl, rfl, rfl⟩

theorem retagMemory_eq_some_iff {memory nextTag calls base parent kind pointer ty tag after counter} :
    retagMemory memory nextTag calls base parent kind pointer ty = some (tag, after, counter) ↔
      after.heap = memory.heap ∧
        ∃ currentCall rest, calls = currentCall :: rest ∧
          retagTyped memory.stacks nextTag calls currentCall base parent kind pointer ty =
            some (tag, after.stacks, counter) := by
  cases calls with
  | nil => simp [retagMemory]
  | cons currentCall rest =>
      simp only [retagMemory, List.head?_cons, Option.bind_eq_bind, Option.bind_some,
        List.cons.injEq]
      cases h : retagTyped memory.stacks nextTag (currentCall :: rest) currentCall base parent kind pointer ty with
      | none => simp [h]
      | some result =>
          obtain ⟨newTag, stacks, next⟩ := result
          cases after
          simp [h, and_left_comm, and_comm, and_assoc, eq_comm]

/-- At a covered offset of a performed typed retag, the local transition is `retag1`. -/
theorem retagTyped_at {stacks nextTag calls currentCall base parent kind pointer ty tag after counter
    newTag refKind protector} {i : Nat}
    (plan : retagPlan nextTag currentCall kind pointer = some (newTag, refKind, protector))
    (success : retagTyped stacks nextTag calls currentCall base parent kind pointer ty =
      some (tag, after, counter)) (covered : i < ty.size) :
    ∃ stack result, stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
      retag1 stack nextTag calls currentCall parent kind pointer
        ((FreezeRun.mask (ty.reborrowRuns refKind))[i]?.getD true) = some (tag, result, counter) := by
  have effect := retagTyped_eq_some_iff.mp success
  have nonzero : ty.size ≠ 0 := by omega
  simp only [plan, nonzero, ↓reduceIte] at effect
  obtain ⟨rfl, rfl, inside, _⟩ := effect
  obtain ⟨stack, result, found, updated, grant⟩ := inside i (by simpa [reborrowRuns_size])
  exact ⟨stack, result, found, updated, retag1_eq_some_iff.mpr (by simp [plan, grant])⟩

theorem retagTyped_outside {stacks nextTag calls currentCall base parent kind pointer ty
    tag after counter loc}
    (success : retagTyped stacks nextTag calls currentCall base parent kind pointer ty =
      some (tag, after, counter)) (outside : loc ∉ base.range ty.size) :
    after[loc]? = stacks[loc]? := by
  have effect := retagTyped_eq_some_iff.mp success
  cases plan : retagPlan nextTag currentCall kind pointer with
  | none =>
      simp only [plan, Prod.mk.injEq] at effect
      rw [effect.2.1]
  | some qualification =>
      obtain ⟨newTag, refKind, protector⟩ := qualification
      by_cases zero : ty.size = 0
      · simp only [plan, zero, ↓reduceIte, Prod.mk.injEq] at effect
        rw [effect.2.1]
      · simp only [plan, zero, ↓reduceIte] at effect
        exact effect.2.2.2 loc (by rwa [reborrowRuns_size])

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
