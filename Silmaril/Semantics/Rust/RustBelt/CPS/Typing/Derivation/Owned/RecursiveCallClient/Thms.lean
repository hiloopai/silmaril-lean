module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveCallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationRecursiveCallClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient

open Iris.ProgramLogic

/-- The two non-atomic read steps select tag zero's base arm or tag one's
recursive arm and restore the unlocked flag cell. -/
theorem flag_branch_steps (heap : Heap) (l : Operational.Location) (tag : Int) (arm : Expr)
    (cell : heap l = some ⟨.rst 0, .lit (.int tag)⟩)
    (nonnegative : 0 ≤ tag) (selected : [baseArm, recursiveArm][tag.toNat]? = some arm) :
    ∃ ready : Heap,
      ContextStep (.case (.read .na1 (.lit (.loc l))) [baseArm, recursiveArm]) heap
        (.case (.read .na2 (.lit (.loc l))) [baseArm, recursiveArm]) ready [] ∧
      ContextStep (.case (.read .na2 (.lit (.loc l))) [baseArm, recursiveArm]) ready
        (.case (.lit (.int tag)) [baseArm, recursiveArm]) heap [] ∧
      HeadStep (.case (.lit (.int tag)) [baseArm, recursiveArm]) heap arm heap [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient.flag_branch_steps
    heap l tag arm cell nonnegative selected

/-- The closed client forwards a boxed unique view through its indexed
self call and base return. The caller reads the view and frees the owner
after ending its lifetime. -/
theorem recursive_call_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient.recursive_call_derived

theorem recursive_call_adequate :
    adequate .NotStuck (entry (mainValue recursive_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate recursive_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient
