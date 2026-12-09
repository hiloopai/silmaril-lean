module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallbackClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationCallbackClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient

open Iris.ProgramLogic

/-- The receiving function calls its boxed callback at a local instantiation,
reads the returned unique view, and recovers and frees the original owner. -/
theorem callback_call_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient.callback_call_derived

theorem callback_call_adequate :
    adequate .NotStuck (entry (mainValue callback_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate callback_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient
