module

public import Silmaril.Wasm.V1.SOS.HostStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def function : Func := ⟨⟨0⟩, [], [.call ⟨0⟩]⟩
def sourceModule : Module := { HostStart.sourceModule with funcs := [function], start := some ⟨1⟩ }
def instanceFor {H : Type} (s : Store H) (a : FuncAddr) : ModuleInst :=
  { types := [⟨[], []⟩], funcs := [a, ⟨s.funcs.length⟩] }
def prepared {H : Type} (s : Store H) (a : FuncAddr) : Prepared H := {
  store := { s with funcs := s.funcs ++ [.wasm ⟨[], []⟩ (instanceFor s a) function] }
  module := instanceFor s a
  start := [.invoke ⟨s.funcs.length⟩] }
def outer {H : Type} (s : Store H) (a : FuncAddr) : Frame := ⟨[], instanceFor s a⟩
def wrap {H : Type} (s : Store H) (a : FuncAddr) (after : Store H) (body : List Admin) : Config H :=
  ⟨after, outer s a, [.frame 0 (outer s a) [.label 0 [] body]]⟩

inductive Phase (H : Type) where
  | invoke | call | host
  | labelResult (after : Store H) (r : Result)
  | frameResult (after : Store H) (r : Result)
  | done (after : Store H) (r : Result)

def config {H : Type} (s : Store H) (a : FuncAddr) : Phase H → Config H
  | .invoke => NoStart.initial (prepared s a)
  | .call => wrap s a (prepared s a).store [.source (.call ⟨0⟩)]
  | .host => wrap s a (prepared s a).store [.invoke a]
  | .labelResult t r => wrap s a t (result r)
  | .frameResult t r => ⟨t, outer s a, [.frame 0 (outer s a) (result r)]⟩
  | .done t r => ⟨t, outer s a, result r⟩

def VoidResult : Result → Prop
  | .trap => True
  | .values vs => vs = []

/-- Only the reached host call is constrained, not all calls of the embedder. -/
def ReturnsVoid {H : Type} (host : HostSemantics H) (fn : H) (s : Store H) : Prop :=
  ∀ t r, host fn s [] (.returned t r) → VoidResult r

/-- Optional exact pointwise reached-store postcondition; no extension is implicit. -/
def ReturnsPost {H : Type} (host : HostSemantics H) (fn : H) (s : Store H)
    (Post : Store H → Prop) : Prop := ∀ t r, host fn s [] (.returned t r) → Post t

inductive Stop where
  | returned | trapped | noResponse | blockedArity | fuelLimit
  deriving DecidableEq

/-- A selected response runner, not a decision procedure for a Prop host relation. -/
def run {H : Type} (reply : Option (HostOutcome Func H)) : Nat → Phase H → Phase H × Stop
  | 0, p => (p, .fuelLimit)
  | fuel + 1, .invoke => run reply fuel .call
  | fuel + 1, .call => run reply fuel .host
  | fuel + 1, .host => match reply with
    | none => (.host, .noResponse)
    | some .diverged => run reply fuel .host
    | some (.returned t r) => run reply fuel (.labelResult t r)
  | fuel + 1, .labelResult t r => run reply fuel (.frameResult t r)
  | fuel + 1, .frameResult t .trap => run reply fuel (.done t .trap)
  | fuel + 1, .frameResult t (.values []) => run reply fuel (.done t (.values []))
  | _ + 1, .frameResult t (.values (v :: vs)) => (.frameResult t (.values (v :: vs)), .blockedArity)
  | _ + 1, .done t r => (.done t r, match r with | .trap => .trapped | .values _ => .returned)
end Silmaril.Wasm.V1.SOS.CallerStart
