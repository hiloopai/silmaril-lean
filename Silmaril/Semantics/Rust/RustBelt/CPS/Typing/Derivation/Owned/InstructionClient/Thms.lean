module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInstructionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient

open Iris.ProgramLogic

theorem instruction_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient.instruction_client_derived

theorem instruction_client_adequate :
    adequate .NotStuck (entry (mainValue instruction_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate instruction_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient
