module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64LitElab.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

def f64ElabSetupState : State :=
  { store := { nodes := #[.root (.valtype ⟨.f64, none⟩)] }, returns := #[0] }

def f64ElabSeqState : State :=
  { f64ElabSetupState with labels := [⟨none, some #[0], [], false⟩] }

def f64BodyStore : Store :=
  { nodes := #[.root (.valtype ⟨.f64, none⟩), .root .float] }

def f64ResultStore : Store :=
  { nodes := #[.root (.valtype ⟨.f64, none⟩), .root (.valtype ⟨.f64, none⟩)] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64BodyElab
