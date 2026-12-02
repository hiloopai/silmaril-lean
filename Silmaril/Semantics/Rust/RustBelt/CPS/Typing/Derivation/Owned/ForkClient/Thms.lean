module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ForkClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationForkClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient

open Iris.ProgramLogic

/-- The worker calls the recursive closure with the captured helper.
The parent frees its separate allocation using its unchanged local context. -/
theorem fork_capture_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient.fork_capture_derived

theorem fork_capture_adequate :
    adequate .NotStuck (entry (mainValue fork_capture_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate fork_capture_derived

/-- From an empty heap the actual fork emits the closed worker and leaves the
parent with its separate allocation. -/
theorem fork_capture_reaches (l : Operational.Location) :
    Reaches ([entry (mainValue fork_capture_derived)], Heap.empty)
      ([.letIn .anon (.lit .poison) (parentAt l), spawnedWorker], Heap.empty.initMem l 2) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient.fork_capture_reaches l

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient
