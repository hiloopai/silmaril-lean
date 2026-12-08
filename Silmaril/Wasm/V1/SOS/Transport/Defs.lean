module

public import Silmaril.Wasm.V1.SOS.TrapStart.Thms
public import Silmaril.Wasm.Versions.Thms
public import Silmaril.Wasm.Behaviour.Semantics.V1
public import Silmaril.Wasm.Behaviour.Semantics.V3.Defs

/-! Opt-in W2 derivation transport over the existing runtime adapters. -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Transport
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- The genuine prepared nop-prefix/unreachable family, not an independent target runner. -/
def initial {H : Type} (s : Store H) (n : Nat) : Config H := NoStart.initial (TrapStart.prepared s n)
def final {H : Type} (s : Store H) (n : Nat) : Config H := TrapStart.config s n .done

/-- The second adapter relates a normalized Core state to the mapped native configuration. -/
def CoreRelated {H : Type} (a : Config H) (c : Silmaril.Wasm.Execution.Core.Config H) : Prop :=
  Silmaril.Wasm.Lime1.Execution.Sim a.toLime c
end Silmaril.Wasm.V1.SOS.Transport
