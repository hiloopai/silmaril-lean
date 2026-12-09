module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs

@[expose] public section

/-! # The elaboration frame of a function `() → i32`

`Elab.elabFuncWith cfg [] [.i32] body lf none` from the empty state runs two setup steps:
* it allocates the return cell `0`, holding `valtype i32`, and records it as the function's
  returns: this is `constElabSetupState`;
* before sequencing the body, it pushes the function's label frame, whose targets are `#[0]`:
  this is `constElabSeqState`.

Neither state depends on the body, the function location `lf`, the config or the environment.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The state after `elabFuncWith`'s setup for `() → i32`: the return cell `0` holds `i32`. -/
def constElabSetupState : State :=
  { store := { nodes := #[.root (.valtype ⟨.i32, none⟩)] }, returns := #[0] }

/-- The state the body's sequence starts from: the setup state with the function's label frame. -/
def constElabSeqState : State :=
  { constElabSetupState with labels := [⟨none, some #[0], [], false⟩] }

/-- The store after the body produced cell `1` as a `.number` literal. -/
def constNumberStore : Store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] }

/-- The store after the final `checkValues` settled cell `1` to `i32`. -/
def constI32Store : Store :=
  { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
