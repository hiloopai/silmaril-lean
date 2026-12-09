module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.PrimitiveClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationPrimitiveClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient

open Iris.ProgramLogic

theorem primitive_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient.primitive_client_derived

/-- The computed comparison selects the writing branch in the actual CPS semantics. -/
theorem primitive_client_selects_true :
    Reaches ([entry (mainValue primitive_client_derived)], Heap.empty)
      ([(whenTrue.subst "return" exitCont.toExpr).subst "flag" (.lit (.int 1))], Heap.empty) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient.primitive_client_selects_true

theorem primitive_client_adequate :
    adequate .NotStuck (entry (mainValue primitive_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate primitive_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient
