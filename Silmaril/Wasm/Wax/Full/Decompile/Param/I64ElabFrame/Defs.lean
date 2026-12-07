module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs

/-! Setup states for the production `() → i64` elaboration frame. -/
@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

def constI64ElabSetupState : State :=
  { store := { nodes := #[.root (.valtype ⟨.i64, none⟩)] }, returns := #[0] }

def constI64ElabSeqState : State :=
  { constI64ElabSetupState with labels := [⟨none, some #[0], [], false⟩] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
