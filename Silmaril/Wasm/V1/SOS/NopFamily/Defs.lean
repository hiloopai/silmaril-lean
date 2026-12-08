module

public import Silmaril.Wasm.V1.SOS.StartInversion.Thms

/-! # Compositional counted native traces and prepared nop-list starts -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopFamily
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

/-- Exact count of existing native transitions, not an alternative step semantics. -/
inductive StepsN {H : Type} (host : HostSemantics H) : Nat → Config H → Config H → Prop where
  | refl (c) : StepsN host 0 c c
  | cons {n a b c} : Step host a b → StepsN host n b c → StepsN host (n + 1) a c

def function (n : Nat) : Func := ⟨⟨0⟩, [], List.replicate n .nop⟩
def sourceModule (n : Nat) : Module := {
  types := [⟨[], []⟩], funcs := [function n], start := some ⟨0⟩ }
def instanceFor {H : Type} (s : Store H) : ModuleInst := {
  types := [⟨[], []⟩], funcs := [⟨s.funcs.length⟩] }
def prepared {H : Type} (s : Store H) (n : Nat) : Prepared H := {
  store := {s with funcs := s.funcs ++ [.wasm ⟨[], []⟩ (instanceFor s) (function n)]}
  module := instanceFor s
  start := [.invoke ⟨s.funcs.length⟩] }
def outer {H : Type} (s : Store H) : Frame := ⟨[], instanceFor s⟩

inductive Phase where
  | invoke | body (remaining : Nat) | frame | done
  deriving DecidableEq

def config {H : Type} (s : Store H) (n : Nat) : Phase → Config H
  | .invoke => NoStart.initial (prepared s n)
  | .body k => ⟨(prepared s n).store, outer s,
      [.frame 0 (outer s) [.label 0 [] (expression (List.replicate k .nop))]]⟩
  | .frame => ⟨(prepared s n).store, outer s, [.frame 0 (outer s) []]⟩
  | .done => ⟨(prepared s n).store, outer s, []⟩

def advance (n : Nat) : Phase → Option Phase
  | .invoke => some (.body n)
  | .body (k + 1) => some (.body k)
  | .body 0 => some .frame
  | .frame => some .done
  | .done => none

inductive Stop where
  | returned | fuelLimit
  deriving DecidableEq

/-- Staged certified-path runner; fuel bounds reductions plus a return observation.
Only run from invoke denotes the actual family entry. -/
def run (n : Nat) : Nat → Phase → Phase × Stop
  | 0, p => (p, .fuelLimit)
  | fuel + 1, p => match advance n p with
    | none => (p, .returned)
    | some q => run n fuel q
end Silmaril.Wasm.V1.SOS.NopFamily
