module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.AccessClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationAccessClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient

open Iris.ProgramLogic

/-- The same Read/Write interface checks dereference, assignment and block
copy, recovering and freeing the changed allocation after its loan ends. -/
theorem access_client_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient.access_client_derived

theorem access_client_adequate :
    adequate .NotStuck (entry (mainValue access_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate access_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient
