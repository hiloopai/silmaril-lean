module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InclusionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInclusionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient

open Iris.ProgramLogic

theorem inclusion_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient.inclusion_client_derived

theorem inclusion_client_adequate :
    adequate .NotStuck (entry (mainValue inclusion_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate inclusion_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient
