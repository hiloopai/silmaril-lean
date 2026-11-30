module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BorrowClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationBorrowClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris.ProgramLogic

theorem borrowed_box_derived : MainDerivation "return" borrowedBoxBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.borrowed_box_derived

/-- The initialized owner is recovered after the unique tag read and lifetime end. -/
theorem borrowed_box_adequate :
    adequate .NotStuck (entry (mainValue borrowed_box_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate borrowed_box_derived

/-- The lexical jump transfers the view, blocked original and disjoint frame. -/
theorem blocked_jump_derived : MainDerivation "return" blockedJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.blocked_jump_derived

/-- The disposer reads through the view and recovers the original at lifetime end. -/
theorem blocked_jump_adequate :
    adequate .NotStuck (entry (mainValue blocked_jump_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate blocked_jump_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
