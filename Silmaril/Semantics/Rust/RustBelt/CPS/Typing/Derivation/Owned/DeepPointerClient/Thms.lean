module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.DeepPointerClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationDeepPointerClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient

open Iris.ProgramLogic

theorem deep_pointer_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient.deep_pointer_client_derived

theorem deep_pointer_client_adequate :
    adequate .NotStuck (entry (mainValue deep_pointer_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate deep_pointer_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient
