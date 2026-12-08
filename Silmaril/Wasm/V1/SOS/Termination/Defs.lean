module

public import Silmaril.Wasm.V1.SOS.Reflection.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Thms
public import Silmaril.Wasm.SingleThreaded.Determinism.Stuck

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination
open Silmaril.Wasm.Execution.Core

abbrev Phase := TrapStart.Phase

def config (H : Type) (n : Nat) : Phase → Config H
  | .invoke => Reflection.entry H n
  | .body k => ⟨(Reflection.entry H n).store, (Reflection.entry H n).frame,
      [.frame 0 (Reflection.entry H n).frame [.label 0 []
        (List.replicate k (.plain .nop) ++ [.plain .unreachable])]]⟩
  | .labelTrap => ⟨(Reflection.entry H n).store, (Reflection.entry H n).frame,
      [.frame 0 (Reflection.entry H n).frame [.label 0 [] [.trap]]]⟩
  | .frameTrap => ⟨(Reflection.entry H n).store, (Reflection.entry H n).frame,
      [.frame 0 (Reflection.entry H n).frame [.trap]]⟩
  | .done => ⟨(Reflection.entry H n).store, (Reflection.entry H n).frame, [.trap]⟩

/-- Rank of the actual Core residuals; the initial call_ref is included. -/
def rank (n : Nat) : Phase → Nat
  | .invoke => n + 4
  | .body k => k + 3
  | .labelTrap => 2
  | .frameTrap => 1
  | .done => 0
end Silmaril.Wasm.V1.SOS.Termination
