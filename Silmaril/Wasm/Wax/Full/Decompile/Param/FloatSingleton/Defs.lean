module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

def floatElabSetupState : State :=
  { store := { nodes := #[.root (.valtype ⟨.f32, none⟩)] }, returns := #[0] }

def floatElabSeqState : State :=
  { floatElabSetupState with labels := [⟨none, some #[0], [], false⟩] }

def floatNumberStore : Store :=
  { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }

def floatF32Store : Store :=
  { nodes := #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩)] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton
