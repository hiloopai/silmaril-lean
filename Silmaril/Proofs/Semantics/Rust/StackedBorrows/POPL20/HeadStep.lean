module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open scoped List

theorem copy_iff {Body : Type} {before after : State} {base tag ty value}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.copy base tag ty) (.copy base tag ty value) after result ↔
      result = .value value ∧ ValueTagsIncluded value before.nextTag ∧
        ∃ memory, copyRange before.memory base ty.size tag before.calls = some (value, memory) ∧
          after = { before with memory } := by
  constructor
  · intro step
    cases step with
    | @copy _ _ _ _ stacks read access bound =>
      exact ⟨rfl, bound, { before.memory with stacks }, copyRange_eq_some_iff.mpr ⟨read, access, rfl⟩, rfl⟩
  · rintro ⟨rfl, bound, ⟨heap, stacks⟩, run, rfl⟩
    obtain ⟨read, access, same⟩ := copyRange_eq_some_iff.mp run
    cases same
    exact .copy read access bound

theorem write_iff {Body : Type} {before after : State} {base tag ty value}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.write base tag ty value) (.write base tag ty value) after result ↔
      result = .value [.poison] ∧ ValueTagsIncluded value before.nextTag ∧
        ∃ memory, writeRange before.memory base ty.size tag before.calls value = some memory ∧
          after = { before with memory } := by
  constructor
  · intro step
    cases step with
    | write length defined access bound =>
      have range := heapRangeDefined_iff.mpr fun i hi => defined i (length ▸ hi)
      exact ⟨rfl, bound, _, writeRange_eq_some_iff.mpr ⟨length, range, access, rfl⟩, rfl⟩
  · rintro ⟨rfl, bound, ⟨heap, stacks⟩, run, rfl⟩
    obtain ⟨length, range, access, same⟩ := writeRange_eq_some_iff.mp run
    cases same
    exact .write length (fun i hi => heapRangeDefined_iff.mp range i (length ▸ hi)) access bound

theorem free_iff {Body : Type} {before after : State} {base tag ty} {result : HeadExpr Body} :
    MemoryHeadStep before (.free base tag ty) (.free base tag ty) after result ↔
      result = .value [.poison] ∧
        ∃ memory, freeRange before.memory base ty.size tag before.calls = some memory ∧
          after = { before with memory } := by
  constructor
  · intro step
    cases step with
    | free block access =>
      exact ⟨rfl, _, freeRange_eq_some_iff.mpr ⟨heapBlockExact_iff.mpr block, access, rfl⟩, rfl⟩
  · rintro ⟨rfl, ⟨heap, stacks⟩, run, rfl⟩
    obtain ⟨block, access, same⟩ := freeRange_eq_some_iff.mp run
    cases same
    exact .free (heapBlockExact_iff.mp block) access

theorem retag_iff {Body : Type} {before after : State} {base parent tag pointer ty kind}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.retag base parent pointer ty kind) (.retag base parent tag pointer ty kind)
        after result ↔
      result = .value [.ptr base tag] ∧
        ∃ memory counter, retagMemory before.memory before.nextTag before.calls base parent kind pointer ty =
          some (tag, memory, counter) ∧ after = { before with memory, nextTag := counter } := by
  constructor
  · intro step
    cases step with
    | @retag _ _ _ _ _ _ call rest stacks counter top retag =>
      exact ⟨rfl, { before.memory with stacks }, counter,
        retagMemory_eq_some_iff.mpr ⟨rfl, call, rest, top, retag⟩, rfl⟩
  · rintro ⟨rfl, ⟨heap, stacks⟩, counter, run, rfl⟩
    obtain ⟨same, call, rest, top, retag⟩ := retagMemory_eq_some_iff.mp run
    cases same
    exact .retag top retag

theorem readMem_tagsIncluded {before : State} {base size value} (wf : before.Wf)
    (read : readMem before.memory.heap base size = some value) :
    ValueTagsIncluded value before.nextTag := by
  intro target tag mem
  cases tag with
  | untagged => trivial
  | tagged id =>
    obtain ⟨length, lookup⟩ := readMem_eq_some_iff.mp read
    obtain ⟨i, hi, atIndex⟩ := List.mem_iff_getElem.mp mem
    have inHeap := (lookup i (length ▸ hi)).trans (List.getElem?_eq_some_iff.mpr ⟨hi, atIndex⟩)
    exact wf.heapTags _ _ _ inHeap

private def StackWf (stack : Stack) (nextTag : Nat) (nextCall : CallId) : Prop :=
  (∀ item ∈ stack, Item.bounded item nextTag nextCall) ∧ (taggedIds stack).Nodup ∧ stack ≠ []

private theorem stackWf_at {before : State} {loc : Location} {stack : Stack} (wf : before.Wf)
    (lookup : before.memory.stacks[loc]? = some stack) : StackWf stack before.nextTag before.nextCall :=
  ⟨(wf.stackItems loc stack lookup).1, (wf.stackItems loc stack lookup).2, wf.stackNonempty loc stack lookup⟩

private theorem stackWf_mono {stack nextTag nextCall counter}
    (wf : StackWf stack nextTag nextCall) (mono : nextTag ≤ counter) :
    StackWf stack counter nextCall := by
  refine ⟨fun item mem => ⟨?_, (wf.1 item mem).2⟩, wf.2⟩
  have bound := (wf.1 item mem).1
  cases tag : item.tag with
  | untagged => trivial
  | tagged id => exact Nat.lt_of_lt_of_le (by simpa only [tag] using bound) mono

private theorem access_stack_wf {stack access tag calls index result nextTag nextCall}
    (wf : StackWf stack nextTag nextCall) (rel : AccessRel stack access tag calls index result) :
    StackWf result nextTag nextCall := by
  obtain ⟨nonempty, metadata⟩ := access_stack_metadata rel
  refine ⟨?_, ?_, nonempty⟩
  · intro item mem
    have found := metadata.subset (List.mem_map_of_mem mem)
    obtain ⟨old, oldMem, equal⟩ := List.mem_map.mp found
    have sameTag : old.tag = item.tag := congrArg Prod.fst equal
    have sameProtector : old.protector = item.protector := congrArg Prod.snd equal
    simpa only [Item.bounded, sameTag, sameProtector] using wf.1 old oldMem
  · have tags : result.map Item.tag <+ stack.map Item.tag := by
      simpa only [List.map_map, Function.comp_def] using metadata.map Prod.fst
    exact (tags.filterMap _).nodup wf.2.1

private theorem update_stacks_wf {before : State} {base : Location} {size counter : Nat} {stacks : Stacks}
    (wf : before.Wf) (mono : before.nextTag ≤ counter)
    (inside : ∀ loc ∈ base.range size, ∃ old result,
      before.memory.stacks[loc]? = some old ∧ stacks[loc]? = some result ∧
        StackWf result counter before.nextCall)
    (outside : ∀ loc, loc ∉ base.range size → stacks[loc]? = before.memory.stacks[loc]?) :
    ({ before with memory := { before.memory with stacks }, nextTag := counter } : State).Wf := by
  have resultWf (loc : Location) (result : Stack) (lookup : stacks[loc]? = some result) :
      StackWf result counter before.nextCall := by
    by_cases covered : loc ∈ base.range size
    · obtain ⟨_, updated, _, found, updatedWf⟩ := inside loc covered
      cases Option.some.inj (found.symm.trans lookup)
      exact updatedWf
    · rw [outside loc covered] at lookup
      exact stackWf_mono (stackWf_at wf lookup) mono
  refine ⟨?_, ?_, ?_, ?_, wf.callsNodup, wf.callsBounded⟩
  · intro loc
    change (before.memory.heap[loc]?).isSome ↔ (stacks[loc]?).isSome
    rw [wf.domains loc]
    by_cases covered : loc ∈ base.range size
    · obtain ⟨_, _, old, updated, _⟩ := inside loc covered
      simp [old, updated]
    · rw [outside loc covered]
  · exact fun loc target id lookup => Nat.lt_of_lt_of_le (wf.heapTags loc target id lookup) mono
  · exact fun loc stack lookup => ⟨(resultWf loc stack lookup).1, (resultWf loc stack lookup).2.1⟩
  · exact fun loc stack lookup => (resultWf loc stack lookup).2.2

private theorem access_preserves_wf {before : State} {base size access tag stacks}
    (wf : before.Wf)
    (success : memoryAccess before.memory.stacks base size access tag before.calls = some stacks) :
    ({ before with memory := { before.memory with stacks } } : State).Wf := by
  obtain ⟨inside, outside⟩ := memoryAccess_eq_some_iff.mp success
  refine update_stacks_wf wf (Nat.le_refl _) ?_ outside
  intro loc covered
  obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
  obtain ⟨old, _, result, found, updated, rel⟩ := inside i hi
  exact ⟨old, result, found, updated, access_stack_wf (stackWf_at wf found) rel⟩

private theorem write_preserves_wf {before : State} {base tag value stacks} {ty : PointeeType}
    (wf : before.Wf)
    (defined : ∀ i : Nat, i < value.length → (before.memory.heap[base.shift i]?).isSome)
    (success : memoryAccess before.memory.stacks base ty.size .write tag before.calls = some stacks)
    (bound : ValueTagsIncluded value before.nextTag) :
    ({ before with memory := ⟨writeMem before.memory.heap base value, stacks⟩ } : State).Wf := by
  have accessed := access_preserves_wf wf success
  refine ⟨?_, ?_, accessed.stackItems, accessed.stackNonempty, wf.callsNodup, wf.callsBounded⟩
  · intro loc
    change ((writeMem before.memory.heap base value)[loc]?).isSome ↔ (stacks[loc]?).isSome
    have domains : (before.memory.heap[loc]?).isSome ↔ (stacks[loc]?).isSome := accessed.domains loc
    rw [← domains]
    by_cases covered : loc ∈ base.range value.length
    · obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
      rw [writeMem_inside hi]
      simp [List.getElem?_eq_getElem hi, defined i hi]
    · rw [writeMem_outside covered]
  · intro loc target id lookup
    change (writeMem before.memory.heap base value)[loc]? = some (.ptr target (.tagged id)) at lookup
    by_cases covered : loc ∈ base.range value.length
    · obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
      rw [writeMem_inside hi] at lookup
      exact bound target (.tagged id) (List.mem_of_getElem? lookup)
    · rw [writeMem_outside covered] at lookup
      exact wf.heapTags loc target id lookup

private theorem free_preserves_wf {before : State} {base size tag stacks}
    (wf : before.Wf)
    (success : memoryDeallocated before.memory.stacks base size tag before.calls = some stacks) :
    ({ before with memory := ⟨freeMem before.memory.heap base size, stacks⟩ } : State).Wf := by
  obtain ⟨inside, outside⟩ := memoryDeallocated_eq_some_iff.mp success
  have stackLookup (loc : Location) :
      stacks[loc]? = if loc ∈ base.range size then none else before.memory.stacks[loc]? := by
    by_cases covered : loc ∈ base.range size
    · rw [ite_eq_left covered]
      obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
      exact (inside i hi).choose_spec.2.1
    · simpa only [ite_eq_right covered] using outside loc covered
  refine ⟨?_, ?_, ?_, ?_, wf.callsNodup, wf.callsBounded⟩
  · intro loc
    change ((freeMem before.memory.heap base size)[loc]?).isSome ↔ (stacks[loc]?).isSome
    rw [freeMem_lookup, stackLookup]
    split
    · rfl
    · exact wf.domains loc
  · intro loc target id lookup
    change (freeMem before.memory.heap base size)[loc]? = some _ at lookup
    rw [freeMem_lookup] at lookup
    split at lookup
    · contradiction
    · exact wf.heapTags loc target id lookup
  · intro loc stack lookup
    change stacks[loc]? = some stack at lookup
    rw [stackLookup] at lookup
    split at lookup
    · contradiction
    · exact wf.stackItems loc stack lookup
  · intro loc stack lookup
    change stacks[loc]? = some stack at lookup
    rw [stackLookup] at lookup
    split at lookup
    · contradiction
    · exact wf.stackNonempty loc stack lookup

private theorem retagPlan_fresh {nextTag call kind pointer tag refKind protector}
    (plan : retagPlan nextTag call kind pointer = some (tag, refKind, protector)) :
    (tag = .tagged nextTag ∨ tag = .untagged) ∧ (protector = none ∨ protector = some call) := by
  cases pointer with
  | ref mutable =>
    cases mutable <;> by_cases entry : kind = .fnEntry <;> simp [retagPlan, entry] at plan <;>
      rcases plan with ⟨rfl, _, rfl⟩ <;> simp
  | raw mutable =>
    by_cases raw : kind = .raw <;> simp [retagPlan, raw] at plan
    rcases plan with ⟨rfl, _, rfl⟩
    simp
  | box =>
    simp [retagPlan] at plan
    rcases plan with ⟨rfl, _, rfl⟩
    simp

private theorem insert_fresh_wf {stack item cut nextTag nextCall}
    (wf : StackWf stack nextTag nextCall)
    (fresh : item.tag = .tagged nextTag ∨ item.tag = .untagged)
    (protectorBound : ∀ call, item.protector = some call → call < nextCall) :
    StackWf (insertDedup stack item cut) (nextTag + 1) nextCall := by
  have widened := stackWf_mono wf (Nat.le_succ _)
  let left := match cut with | 0 => none | i + 1 => stack[i]?
  change StackWf
    (if left = some item ∨ stack[cut]? = some item
     then stack else stack.take cut ++ item :: stack.drop cut) (nextTag + 1) nextCall
  by_cases duplicate : left = some item ∨ stack[cut]? = some item
  · rw [ite_eq_left duplicate]
    exact widened
  · rw [ite_eq_right duplicate]
    have order : stack.take cut ++ item :: stack.drop cut ~ item :: stack := by
      simpa only [List.take_append_drop] using
        (List.perm_middle (a := item) (l₁ := stack.take cut) (l₂ := stack.drop cut))
    have tags : (taggedIds (stack.take cut ++ item :: stack.drop cut)).Perm (taggedIds (item :: stack)) :=
      (order.map Item.tag).filterMap _
    refine ⟨?_, tags.nodup_iff.mpr ?_, ?_⟩
    · intro member mem
      rcases List.mem_cons.mp (order.mem_iff.mp mem) with rfl | old
      · refine ⟨?_, ?_⟩
        · rcases fresh with tagged | untagged
          · simp [tagged]
          · simp [untagged]
        · cases found : member.protector with
          | none => trivial
          | some call => exact protectorBound call found
      · exact widened.1 member old
    · rcases fresh with tagged | untagged
      · have absent : nextTag ∉ taggedIds stack := by
          intro mem
          obtain ⟨oldTag, oldMem, taggedID⟩ := List.mem_filterMap.mp mem
          obtain ⟨old, inStack, rfl⟩ := List.mem_map.mp oldMem
          cases oldTagEq : old.tag with
          | untagged => simp [oldTagEq] at taggedID
          | tagged id =>
            have same : id = nextTag := by simpa [oldTagEq] using taggedID
            have bound : id < nextTag := by simpa only [Item.bounded, oldTagEq] using (wf.1 old inStack).1
            exact (Nat.ne_of_lt bound) same
        have consTags : taggedIds (item :: stack) = nextTag :: taggedIds stack := by
          unfold taggedIds
          rw [List.map_cons, tagged]
          rfl
        rw [consTags]
        exact List.nodup_cons.mpr ⟨absent, wf.2.1⟩
      · simpa only [taggedIds, List.map_cons, untagged, List.filterMap_cons_none] using wf.2.1
    · intro empty
      have mem := order.mem_iff.mpr (show item ∈ item :: stack from List.mem_cons_self)
      simp [empty] at mem

private theorem grant_stack_wf {stack parent item calls result nextTag nextCall}
    (wf : StackWf stack nextTag nextCall) (grant : GrantRel stack parent item calls result)
    (fresh : item.tag = .tagged nextTag ∨ item.tag = .untagged)
    (protectorBound : ∀ call, item.protector = some call → call < nextCall) :
    StackWf result (nextTag + 1) nextCall := by
  unfold GrantRel at grant
  split at grant
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := grant
    exact insert_fresh_wf wf fresh protectorBound
  · obtain ⟨_, _, access, rfl⟩ := grant
    exact insert_fresh_wf (access_stack_wf wf access) fresh protectorBound

private theorem retag_preserves_wf {before : State} {base parent tag pointer ty kind call rest stacks counter}
    (wf : before.Wf) (top : before.calls = call :: rest)
    (success : retagTyped before.memory.stacks before.nextTag before.calls call base parent kind pointer ty =
      some (tag, stacks, counter)) :
    ({ before with memory := { before.memory with stacks }, nextTag := counter } : State).Wf := by
  have spec := retagTyped_eq_some_iff.mp success
  cases plan : retagPlan before.nextTag call kind pointer with
  | none =>
    simp only [plan, Prod.mk.injEq] at spec
    obtain ⟨_, rfl, rfl⟩ := spec
    exact wf
  | some qualified =>
    obtain ⟨newTag, refKind, protector⟩ := qualified
    by_cases zero : ty.size = 0
    · simp only [plan, ite_eq_left zero, Prod.mk.injEq] at spec
      obtain ⟨_, rfl, rfl⟩ := spec
      exact wf
    · simp only [plan, ite_eq_right zero] at spec
      obtain ⟨_, rfl, inside, outside⟩ := spec
      obtain ⟨fresh, protectorCase⟩ := retagPlan_fresh plan
      have protectorBound : ∀ id, protector = some id → id < before.nextCall := by
        intro id equal
        rcases protectorCase with rfl | rfl
        · contradiction
        · cases Option.some.inj equal
          exact wf.callsBounded call (by simp [top])
      refine update_stacks_wf wf (Nat.le_succ _) ?_ outside
      intro loc covered
      obtain ⟨i, hi, rfl⟩ := mem_range.mp covered
      obtain ⟨old, result, found, updated, grant⟩ := inside i hi
      exact ⟨old, result, found, updated, grant_stack_wf (stackWf_at wf found) grant fresh protectorBound⟩

theorem retag_result_included {Body : Type} {before after : State} {base parent tag pointer ty kind}
    {result : HeadExpr Body}
    (step : MemoryHeadStep before (.retag base parent pointer ty kind) (.retag base parent tag pointer ty kind)
      after result) (parentBound : parent.Included before.nextTag) : tag.Included after.nextTag := by
  cases step with
  | @retag _ _ _ _ _ _ call _ _ _ _ success =>
    have spec := retagTyped_eq_some_iff.mp success
    cases plan : retagPlan before.nextTag call kind pointer with
    | none =>
      simp only [plan, Prod.mk.injEq] at spec
      obtain ⟨rfl, _, rfl⟩ := spec
      exact parentBound
    | some qualified =>
      obtain ⟨newTag, refKind, protector⟩ := qualified
      by_cases zero : ty.size = 0
      · simp only [plan, ite_eq_left zero, Prod.mk.injEq] at spec
        obtain ⟨rfl, _, rfl⟩ := spec
        exact parentBound
      · simp only [plan, ite_eq_right zero] at spec
        obtain ⟨rfl, rfl, _⟩ := spec
        rcases (retagPlan_fresh plan).1 with rfl | rfl <;> simp [Tag.Included]

theorem memoryHeadStep_preserves_wf {Body : Type} {before after : State}
    {redex result : HeadExpr Body} {event : HeadEvent}
    (step : MemoryHeadStep before redex event after result) (wf : before.Wf) : after.Wf := by
  cases step with
  | alloc step => exact step.preserves_wf wf
  | initCall _ step => exact step.preserves_wf wf
  | endCall step => exact step.preserves_wf wf
  | copy _ access _ => exact access_preserves_wf wf access
  | write _ defined access bound => exact write_preserves_wf wf defined access bound
  | free _ access => exact free_preserves_wf wf access
  | retag top retag => exact retag_preserves_wf wf top retag

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
