module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Access

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Lookup returns exactly the topmost granting item and its two sides. -/
theorem findGranting_eq_some_iff {stack access tag above grantor below} :
    findGranting access tag stack = some (above, grantor, below) ↔
      FirstGrant stack access tag above grantor below :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.findGranting_eq_some_iff

/-- The executable cut keeps exactly the permitted suffix of the prefix above the grantor. -/
theorem splitWrite_eq_some_iff {permission above removed kept} :
    splitWrite permission above = some (removed, kept) ↔
      WriteSplit permission above removed kept :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.splitWrite_eq_some_iff

/-- Executable and relational access agree on success, the old index, and the full new stack.
This holds for all stacks and active call lists. -/
theorem access1_eq_some_iff {stack access tag calls index result} :
    access1 stack access tag calls = some (index, result) ↔
      AccessRel stack access tag calls index result :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.access1_eq_some_iff

/-- A successful access preserves the ordered list of full actively protected items,
including their permissions, tags, and multiplicity. -/
theorem access1_preserves_protected {stack access tag calls index result}
    (success : access1 stack access tag calls = some (index, result)) :
    result.filter (Item.isProtected calls) = stack.filter (Item.isProtected calls) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.access1_preserves_protected success

/-- A successful deallocation check requires a write-granting item and an empty list of
actively protected items anywhere in the original stack. -/
theorem dealloc1_eq_some_iff {stack tag calls} :
    dealloc1 stack tag calls = some () ↔
      (∃ item ∈ stack, item.matches .write tag = true) ∧
      stack.filter (Item.isProtected calls) = [] :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.dealloc1_eq_some_iff

/-- Grant success and its result agree with the insertion and access premises. -/
theorem grant_eq_some_iff {stack parent item calls result} :
    grant stack parent item calls = some result ↔ GrantRel stack parent item calls result :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.grant_eq_some_iff

/-- The grant premises for the item selected at a single reborrowed location. -/
theorem reborrow1_eq_some_iff {stack parent newTag kind frozen protector calls result} :
    reborrow1 stack parent newTag kind frozen protector calls = some result ↔
      GrantRel stack parent ⟨kind.permission frozen, newTag, protector⟩ calls result :=
  grant_eq_some_iff

/-- The exact successful retag outcomes for a covered location. An ignored raw pointer leaves
the input intact. A performed retag requires the grant premises and advances the counter. -/
theorem retag1_eq_some_iff {stack nextTag calls currentCall parent kind pointer frozen result} :
    retag1 stack nextTag calls currentCall parent kind pointer frozen = some result ↔
      match retagPlan nextTag currentCall kind pointer with
      | none => result = (parent, stack, nextTag)
      | some (newTag, refKind, protector) =>
        ∃ after, GrantRel stack parent ⟨refKind.permission frozen, newTag, protector⟩ calls after ∧
          result = (newTag, after, nextTag + 1) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retag1_eq_some_iff

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
