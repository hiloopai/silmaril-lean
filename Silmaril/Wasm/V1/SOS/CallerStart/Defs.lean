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
end Silmaril.Wasm.V1.SOS.CallerStart
