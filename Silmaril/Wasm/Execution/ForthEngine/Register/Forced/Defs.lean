module

public import Silmaril.Wasm.Execution.Core.Step

/-! # Deterministic prefixes of Core reductions -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core

variable {H : Type}

/-- A finite prefix in which each instruction has a unique successor.
The profile and host need not be deterministic after this prefix. -/
def Forced (P : Numerics.Profile) (host : HostSemantics H) (c d : Config H) : Prop :=
  Relation.ReflTransGen (fun x y => Step P host x y ∧ ∀ z, Step P host x z → z = y) c d

end Silmaril.Wasm.Execution.ForthEngine.Register
