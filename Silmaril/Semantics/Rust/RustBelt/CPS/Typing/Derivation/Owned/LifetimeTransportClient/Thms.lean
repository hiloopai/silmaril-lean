module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.LifetimeTransportClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationLifetimeTransportClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient

open Iris.ProgramLogic

/-- Both external edges are used. One changes the lifetime of the unique
input and the other transports death for the original blocked owner. -/
theorem lifetime_transport_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient.lifetime_transport_client_derived

/-- The receiver reads the same allocation and frees both original boxes after ending the parent. -/
theorem lifetime_transport_client_adequate :
    adequate .NotStuck (entry (mainValue lifetime_transport_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate lifetime_transport_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient
