module

import Silmaril.Semantics.Rust.StackedBorrows.Thms

/-!
# Stacked Borrows single-location trace examples

Kernel-checked trace examples (`rfl` / `decide`) exercising `Silmaril.Semantics.Rust.StackedBorrows`.
These are concrete regression tests, distinct from the general step theorems in
`Silmaril.Semantics.Rust.StackedBorrows.Thms`.

Run with:
```sh
lake build --wfail +Silmaril.Semantics.Rust.StackedBorrows.Tests
```
-/

namespace Silmaril.Semantics.Rust.StackedBorrows

private def setup : List Action := [.retag 0, .retag 1]
private def childThenParent : List Action := setup ++ [.write 2 7, .write 1 9]
private def parentThenChild : List Action := setup ++ [.write 1 9, .write 2 7]

example : run (State.initial 4) setup =
    ([.retagged 1, .retagged 2], .ok ⟨4, [2, 1, 0], 3⟩) := rfl

example : run (State.initial 4) (setup ++ [.write 2 7]) =
    ([.retagged 1, .retagged 2, .wrote], .ok ⟨7, [2, 1, 0], 3⟩) := rfl

example : AdmittedTrace childThenParent := rfl
example : run (State.initial 4) childThenParent =
    ([.retagged 1, .retagged 2, .wrote, .wrote], .ok ⟨9, [1, 0], 3⟩) := rfl

example : AdmittedTrace parentThenChild := rfl
example : run (State.initial 4) parentThenChild =
    ([.retagged 1, .retagged 2, .wrote], .error (.noGrantingItem 2)) := rfl

-- Retagging a live parent under another tag invalidates the tag above the parent.
example : run (State.initial 4) (setup ++ [.retag 1]) =
    ([.retagged 1, .retagged 2, .retagged 3], .ok ⟨4, [3, 1, 0], 4⟩) := rfl

-- Removing a tag does not make its number available for reuse.
example : run (State.initial 4) (setup ++ [.write 1 9, .retag 1, .retag 2]) =
    ([.retagged 1, .retagged 2, .wrote, .retagged 3], .error (.noGrantingItem 2)) := rfl

-- The first fault stops execution, even when the next write would be permitted.
example : run (State.initial 4) (parentThenChild ++ [.write 0 0]) =
    ([.retagged 1, .retagged 2, .wrote], .error (.noGrantingItem 2)) := rfl

-- An unissued tag is outside the trace language even if execution could report a fault.
example : ¬ AdmittedTrace (setup ++ [.write 3 9]) := by
  unfold AdmittedTrace
  decide

end Silmaril.Semantics.Rust.StackedBorrows
