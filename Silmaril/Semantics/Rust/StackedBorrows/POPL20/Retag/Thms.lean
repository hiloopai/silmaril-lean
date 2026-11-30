module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Retag

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Each scalar in the type has exactly one position in the visitor's mask. -/
theorem freezeRuns_size (ty : PointeeType) : (FreezeRun.mask ty.freezeRuns).length = ty.size :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.freezeRuns_size ty

theorem reborrowRuns_size (ty : PointeeType) (kind : ReborrowKind) :
    (FreezeRun.mask (ty.reborrowRuns kind)).length = ty.size :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.reborrowRuns_size ty kind

/-- Every covered original stack must satisfy the grant premises for its layout-derived
permission. The output has the exact local grant result there and frames every other lookup. -/
theorem reborrowTyped_eq_some_iff {stacks base ty parent newTag kind protector calls after} :
    reborrowTyped stacks base ty parent newTag kind protector calls = some after ↔
      ReborrowPointwise stacks after base (FreezeRun.mask (ty.reborrowRuns kind))
        parent newTag kind protector calls :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.reborrowTyped_eq_some_iff

/-- Characterize success solely in terms of the original stacks and per-offset grant witnesses. -/
theorem reborrowTyped_succeeds_iff {stacks base ty parent newTag kind protector calls} :
    (∃ after, reborrowTyped stacks base ty parent newTag kind protector calls = some after) ↔
      ∀ i : Nat, i < ty.size → ∃ stack result,
        stacks[base.shift i]? = some stack ∧
          GrantRel stack parent
            ⟨kind.permission ((FreezeRun.mask (ty.reborrowRuns kind))[i]?.getD true), newTag, protector⟩
            calls result :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.reborrowTyped_succeeds_iff

theorem reborrowTyped_zero {stacks base ty parent newTag kind protector calls} (zero : ty.size = 0) :
    reborrowTyped stacks base ty parent newTag kind protector calls = some stacks :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.reborrowTyped_zero zero

/-- An ignored raw pointer or qualified zero-sized pointer preserves the tag, stacks and counter.
A performed retag advances the counter once and satisfies the exact typed grant and frame conditions. -/
theorem retagTyped_eq_some_iff {stacks nextTag calls currentCall base parent kind pointer ty
    tag after counter} :
    retagTyped stacks nextTag calls currentCall base parent kind pointer ty = some (tag, after, counter) ↔
      match retagPlan nextTag currentCall kind pointer with
      | none => (tag, after, counter) = (parent, stacks, nextTag)
      | some (newTag, refKind, protector) =>
        if ty.size = 0 then (tag, after, counter) = (parent, stacks, nextTag)
        else tag = newTag ∧ counter = nextTag + 1 ∧
          ReborrowPointwise stacks after base (FreezeRun.mask (ty.reborrowRuns refKind))
            parent newTag refKind protector calls :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retagTyped_eq_some_iff

/-- The synchronized memory operation uses the top active call and preserves the entire heap. -/
theorem retagMemory_eq_some_iff {memory nextTag calls base parent kind pointer ty tag after counter} :
    retagMemory memory nextTag calls base parent kind pointer ty = some (tag, after, counter) ↔
      after.heap = memory.heap ∧
        ∃ currentCall rest, calls = currentCall :: rest ∧
          retagTyped memory.stacks nextTag calls currentCall base parent kind pointer ty =
            some (tag, after.stacks, counter) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retagMemory_eq_some_iff

/-- The output at a covered offset of a performed typed retag agrees with `retag1`. -/
theorem retagTyped_at {stacks nextTag calls currentCall base parent kind pointer ty tag after counter
    newTag refKind protector} {i : Nat}
    (plan : retagPlan nextTag currentCall kind pointer = some (newTag, refKind, protector))
    (success : retagTyped stacks nextTag calls currentCall base parent kind pointer ty =
      some (tag, after, counter)) (covered : i < ty.size) :
    ∃ stack result, stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
      retag1 stack nextTag calls currentCall parent kind pointer
        ((FreezeRun.mask (ty.reborrowRuns refKind))[i]?.getD true) = some (tag, result, counter) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retagTyped_at plan success covered

/-- Outside the pointee's range, all original stack lookups are preserved. -/
theorem retagTyped_outside {stacks nextTag calls currentCall base parent kind pointer ty
    tag after counter loc}
    (success : retagTyped stacks nextTag calls currentCall base parent kind pointer ty =
      some (tag, after, counter)) (outside : loc ∉ base.range ty.size) :
    after[loc]? = stacks[loc]? :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retagTyped_outside success outside

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
