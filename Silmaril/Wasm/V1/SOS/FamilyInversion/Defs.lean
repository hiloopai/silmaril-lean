module

public import Silmaril.Wasm.V1.SOS.NopFamily.Thms

/-! # Native inversion and maximal execution lengths for the prepared nop family -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FamilyInversion
open Silmaril.Wasm.Execution Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.SOS.NopFamily

/-- Remaining native reductions, excluding the final runner observation. -/
def rank (n : Nat) : Phase → Nat
  | .invoke => n + 3
  | .body k => k + 2
  | .frame => 1
  | .done => 0

/-- Finite maximality means native terminality, not fuel exhaustion. -/
def Terminal {H : Type} (host : HostSemantics H) (c : Config H) : Prop :=
  ∀ d, ¬ Step host c d
end Silmaril.Wasm.V1.SOS.FamilyInversion
