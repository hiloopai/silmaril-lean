module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveTypeClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationRecursiveTypeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient

open Iris.ProgramLogic

theorem recursive_type_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient.recursive_type_client_derived

theorem recursive_type_client_adequate :
    adequate .NotStuck (entry (mainValue recursive_type_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate recursive_type_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient
