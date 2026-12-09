module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.SelectedContinuationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationSelectedContinuationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient

open Iris Iris.ProgramLogic

/-- The first branch allocates a box and transfers it on the self jump.
The true branch frees the box and the same captured frame. -/
theorem derived : MainDerivation "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient.derived

theorem selected_continuation_sound {reached : Config}
    (reach : Reaches ([entry (mainValue derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound derived reach

theorem selected_continuation_adequate :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient
