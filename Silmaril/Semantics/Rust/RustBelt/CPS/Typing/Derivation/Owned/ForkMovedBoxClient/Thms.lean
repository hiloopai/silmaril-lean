module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ForkMovedBoxClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationForkMovedBoxClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient

open Iris.ProgramLogic

/-- The fork transfers a typed function and a live initialized box. The
parent's deletion consumes only the remaining two-cell allocation. -/
theorem fork_moved_box_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient.fork_moved_box_derived

theorem fork_moved_box_adequate :
    adequate .NotStuck (entry (mainValue fork_moved_box_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate fork_moved_box_derived

/-- Actual allocation and tag initialization lead to a fork whose emitted
child receives the initialized address and whose parent retains a distinct block. -/
theorem fork_moved_box_reaches (frame sent : Operational.Location) (separate : sent.block ≠ frame.block) :
    Reaches ([entry (mainValue fork_moved_box_derived)], Heap.empty)
      ([.letIn .anon (.lit .poison) (ForkClient.parentAt frame), movedWorker sent],
        ((Heap.empty.initMem frame 2).initMem sent 1).set sent ⟨.rst 0, .lit (.int 0)⟩) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient.fork_moved_box_reaches
    frame sent separate

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient
