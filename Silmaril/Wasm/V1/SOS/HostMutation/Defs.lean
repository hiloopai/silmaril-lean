module
public import Silmaril.Wasm.V1.SOS.CallerTransport.Thms
public import Silmaril.Wasm.Execution.Core.Values

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostMutation
open Silmaril.Wasm.Execution.Core

/-- The existing CallerStart changed-global control: append a fresh mutable i32 slot. -/
def global : Silmaril.Wasm.Execution.Runtime.GlobalInst := ⟨.int .i32 9, .var⟩
def change {Code H : Type} (s : Silmaril.Wasm.Execution.Runtime.Store Code H) :
    Silmaril.Wasm.Execution.Runtime.Store Code H := {s with globals := [global]}
def coreChange {H : Type} (s : Store H) : Store H := {s with globals := [global.toCore]}

/-- Exact store-changing outcome policy. A (reply enabled) and D (explicit divergence) are independent. -/
def runtimeHost {Code : Type} (A D : Prop) : Silmaril.Wasm.Execution.Runtime.HostSemantics Code Unit :=
  fun _ s args out => match out with
  | .returned t r => args = [] ∧ t = change s ∧ r = .trap ∧ A
  | .diverged => args = [] ∧ D

def coreHost (A D : Prop) : HostSemantics Unit :=
  fun _ s args out => match out with
  | .returned t r => args = [] ∧ t = coreChange s ∧ r = .trap ∧ A
  | .diverged => args = [] ∧ D

def after := change CallerTransport.prepared.store
/-- Exact observable global state, retaining mutability and numeric payload but not erased declared type. -/
def projection {H : Type} (s : Store H) := s.globals.map fun g => (g.type.mutability, g.value)
end Silmaril.Wasm.V1.SOS.HostMutation
