module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.HigherOrderClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationHigherOrderClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient

open Iris.ProgramLogic

theorem relay_subtype (L : LocalCtx) : FunctionSubtype L [] relaySource relayTarget :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient.relay_subtype L

theorem derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient.derived

theorem adequate_main : adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient
