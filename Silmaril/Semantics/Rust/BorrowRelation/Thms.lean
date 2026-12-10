module

public import Silmaril.Semantics.Rust.BorrowRelation.Defs
import Silmaril.Proofs.Semantics.Rust.BorrowRelation.Trace

public section

/-!
# Trace-relation theorems for Stacked Borrows and Tree Borrows

Kernel-checked theorems relating the merged single-location `StackedBorrows` and
`TreeBorrows` Lean slices (proved in `Silmaril.Proofs.Semantics.Rust.BorrowRelation.Trace`;
see `docs/projects/compilers/rust-model-relations.md` for detailed notes):

- `nested_agreement` proves universal agreement over all initial bytes and finite newest-tag
  `Event` traces (arbitrary nesting depth and interleaving of unprotected mutable retags and
  writes).
- `sibling_retag_separates` exhibits a concrete three-action separating trace in the broader
  issued-tag fragment (two mutable retags from the root, then a write via the first child),
  showing why the newest-tag restriction is load-bearing.

Both statements use only the public runner interfaces of the two slices and do not assert an
equivalence of the full POPL 2020 / PLDI 2025 paper semantics or Miri.
-/

namespace Silmaril.Semantics.Rust.BorrowRelation

/-- For every finite trace of unprotected mutable retags and writes through the newest
tag, both one-location runs succeed, their per-event observations agree after tag
projection, and the final integer is the unsigned value of the final byte. -/
theorem nested_agreement (initial : UInt8) (events : List Event) :
    ∃ stackedFinal treeFinal stackedObs treeObs,
      StackedBorrows.run (StackedBorrows.State.initial (Int.ofNat initial.toNat))
          (stackedActions 0 events) = (stackedObs, .ok stackedFinal) ∧
      (TreeBorrows.State.initial initial).run (treeActions TreeBorrows.Tag.root 1 events) =
          .ok (treeFinal, treeObs) ∧
      treeObs.map projectObservation = stackedObs.map some ∧
      stackedFinal.value = Int.ofNat treeFinal.value.toNat :=
  Proofs.Semantics.Rust.BorrowRelation.nested_agreement initial events

/-- Allowing any previously issued tag as the operand gives a concrete separating trace.
Two mutable retags from the root issue tags `1` and `2` (paths `[1]` and `[2]`).
In Stacked Borrows the second retag has a write effect on `0` that pops `1`, so writing
through `1` faults with `noGrantingItem 1`; in Tree Borrows the second retag applies a
foreign read to `[1]` that preserves its `.reserved` permission, so writing through `[1]`
activates it and succeeds. -/
theorem sibling_retag_separates :
    let stacked := [StackedBorrows.Action.retag 0, .retag 0, .write 1 13]
    let tree := [TreeBorrows.Action.retag TreeBorrows.Tag.root .mutable,
      .retag TreeBorrows.Tag.root .mutable, .write [1] 13]
    StackedBorrows.AdmittedTrace stacked ∧
    StackedBorrows.run (StackedBorrows.State.initial 10) stacked =
      ([.retagged 1, .retagged 2], .error (.noGrantingItem 1)) ∧
    ((TreeBorrows.State.initial 10).run tree).toOption.map
      (fun (state, observations) => (state.value, observations)) =
      some (13, [.retagged [1], .retagged [2], .written]) :=
  Proofs.Semantics.Rust.BorrowRelation.sibling_retag_separates

end Silmaril.Semantics.Rust.BorrowRelation
