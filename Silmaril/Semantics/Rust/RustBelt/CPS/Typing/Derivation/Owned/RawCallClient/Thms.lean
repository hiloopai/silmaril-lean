module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RawCallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationRawCallClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient

open Iris.ProgramLogic

theorem derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient.derived

theorem closed_adequate :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

theorem closed_sound {reached : Config} (reach : Reaches ([entry (mainValue derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound derived reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RawCallClient
