module

public import Silmaril.Languages.Rust.BorrowLowering.Defs
import Silmaril.Proofs.Languages.Rust.BorrowLowering.Admission

public section

namespace Silmaril.Languages.Rust.BorrowLowering

open Silmaril.Semantics.Rust

/-- Every successful Stacked projection of a source derivation is in scope.
Issued tags may still fault during Stacked execution. -/
theorem stacked_project_admitted {items : List FnItem} {block : Block} {plan : Plan}
    (lowered : Lowers items block plan) {actions : List StackedBorrows.Action}
    (projected : plan.projectStacked = .ok actions) : StackedBorrows.AdmittedTrace actions :=
  Proofs.Languages.Rust.BorrowLowering.stacked_project_admitted lowered projected

/-- Tree admits exactly the plans whose native replay succeeds. -/
theorem tree_admitted_iff (plan : Plan) :
    TreeBorrows.AdmittedTrace plan.treeInitial plan.treeActions ↔
      ∃ replay, plan.replayTree = .ok replay :=
  Proofs.Languages.Rust.BorrowLowering.tree_admitted_iff plan

end Silmaril.Languages.Rust.BorrowLowering
