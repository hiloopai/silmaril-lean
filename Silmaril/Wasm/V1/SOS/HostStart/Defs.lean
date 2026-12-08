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

inductive Phase (H : Type) where
  | invoke
  | complete (after : Store H) (r : Result)

def phaseConfig {H : Type} (s : Store H) (a : FuncAddr) : Phase H → Config H
  | .invoke => initial s a
  | .complete after r => finished after a r

inductive Stop where
  | returned | trapped | noResponse | fuelLimit
  deriving DecidableEq

/-- A selected allowed response, or a proof that no response exists. Not host determinism. -/
def ReplyMatches {H : Type} (host : HostSemantics H) (fn : H) (s : Store H)
    (reply : Option (HostOutcome Func H)) : Prop := match reply with
  | none => ∀ out, ¬ host fn s [] out
  | some out => host fn s [] out

/-- Opt-in bounded runner for an explicitly selected response, certified by ReplyMatches. -/
def run {H : Type} (reply : Option (HostOutcome Func H)) : Nat → Phase H → Phase H × Stop
  | 0, p => (p, .fuelLimit)
  | fuel + 1, .invoke => match reply with
    | none => (.invoke, .noResponse)
    | some .diverged => run reply fuel .invoke
    | some (.returned after r) => run reply fuel (.complete after r)
  | _ + 1, .complete after r =>
    (.complete after r, match r with | .trap => .trapped | .values _ => .returned)
end Silmaril.Wasm.V1.SOS.HostStart
