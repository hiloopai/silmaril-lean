module

public import Silmaril.Wasm.V1.SOS.Transport.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Determinism.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Reflection
open Silmaril.Wasm.Execution.Core

/-- The exact existing mapped prepared entry, not a constructed comparison runner. -/
def entry (H : Type) (n : Nat) : Config H :=
  (Transport.initial ({} : Silmaril.Wasm.V1.Execution.Store H) n).toLime.toCore

/-- Explicit host-free target subdomain of the preceding compatible-host domain. -/
def targetHost {H : Type} : HostSemantics H := fun _ _ _ _ => False
end Silmaril.Wasm.V1.SOS.Reflection
