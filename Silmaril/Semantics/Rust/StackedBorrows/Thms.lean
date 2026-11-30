module

public import Silmaril.Semantics.Rust.StackedBorrows.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.Write

public section

/-!
# Stacked Borrows single-location step theorems

General characterizations of `step` for writes (`OS-access`, Fig. 3) and mutable-reference
retags (`OS-retag` / `GrantTag`, Fig. 4). The underlying stack lemmas are proved in
`Silmaril.Proofs.Semantics.Rust.StackedBorrows.Write`. Concrete trace regressions live in
`Silmaril.Semantics.Rust.StackedBorrows.Tests`.
-/

namespace Silmaril.Semantics.Rust.StackedBorrows

/-- The topmost occurrence of the write tag grants the access. As in Figure 3 of
the POPL paper, a `Unique` write removes precisely the items above it. -/
theorem step_write_of_split (state : State) (tag : Tag) (value : Int) (above below : List Tag)
    (stack_eq : state.stack = above ++ tag :: below) (topmost : tag ∉ above) :
    step state (.write tag value) = .ok (.wrote, { state with stack := tag :: below, value := value }) := by
  simp [step, Action.tag, stack_eq,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_split tag above below topmost]

/-- A write with no granting item faults. In particular, an earlier write may have
removed the tag even though it is still in scope for the trace. -/
theorem step_write_of_not_mem (state : State) (tag : Tag) (value : Int) (absent : tag ∉ state.stack) :
    step state (.write tag value) = .error (.noGrantingItem tag) := by
  simp [step, Action.tag,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_not_mem tag state.stack absent]

/-- As in Figure 4 (`Reborrow` / `GrantTag`), a default mutable-reference retag removes
items above the topmost occurrence of `parent`, preserves `state.value`, and pushes a
fresh tag on top of the stack. -/
theorem step_retag_of_split (state : State) (parent : Tag) (above below : List Tag)
    (stack_eq : state.stack = above ++ parent :: below) (topmost : parent ∉ above) :
    step state (.retag parent) = .ok (.retagged state.nextTag,
      { state with stack := state.nextTag :: parent :: below, nextTag := state.nextTag + 1 }) := by
  simp [step, Action.tag, stack_eq,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_split parent above below topmost]

/-- A retag whose parent tag has no granting item faults without advancing `nextTag`. -/
theorem step_retag_of_not_mem (state : State) (parent : Tag) (absent : parent ∉ state.stack) :
    step state (.retag parent) = .error (.noGrantingItem parent) := by
  simp [step, Action.tag,
    Proofs.Semantics.Rust.StackedBorrows.writeStack_of_not_mem parent state.stack absent]

end Silmaril.Semantics.Rust.StackedBorrows
