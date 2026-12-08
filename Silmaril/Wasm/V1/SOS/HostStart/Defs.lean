module

public import Silmaril.Wasm.V1.SOS.TrapStart.Thms
public import Silmaril.Wasm.V1.Execution.Callout

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def sourceModule : Module := {
  types := [⟨[], []⟩], imports := [⟨"env", "start", .func ⟨0⟩⟩], start := some ⟨0⟩ }
def instanceFor (a : FuncAddr) : ModuleInst := { types := [⟨[], []⟩], funcs := [a] }
def prepared {H : Type} (s : Store H) (a : FuncAddr) : Prepared H :=
  ⟨s, instanceFor a, [.invoke a]⟩
def initial {H : Type} (s : Store H) (a : FuncAddr) : Config H := NoStart.initial (prepared s a)
def finished {H : Type} (s : Store H) (a : FuncAddr) (r : Result) : Config H :=
  ⟨s, ⟨[], instanceFor a⟩, result r⟩
def callout {H : Type} (a : FuncAddr) (fn : H) : Runtime.Callout H Instr :=
  ⟨.hole, a, ⟨[], []⟩, fn, []⟩
end Silmaril.Wasm.V1.SOS.HostStart
