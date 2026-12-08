module

public import Silmaril.Wasm.V1.SOS.FamilyInversion.Thms

/-! # Real prepared starts with a nop prefix and native unreachable -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.TrapStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def function (n : Nat) : Func := ⟨⟨0⟩, [], List.replicate n .nop ++ [.unreachable]⟩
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
  | invoke | body (remaining : Nat) | labelTrap | frameTrap | done
  deriving DecidableEq

def config {H : Type} (s : Store H) (n : Nat) : Phase → Config H
  | .invoke => NoStart.initial (prepared s n)
  | .body k => ⟨(prepared s n).store, outer s,
      [.frame 0 (outer s) [.label 0 []
        (expression (List.replicate k .nop ++ [.unreachable]))]]⟩
  | .labelTrap => ⟨(prepared s n).store, outer s, [.frame 0 (outer s) [.label 0 [] [.trap]]]⟩
  | .frameTrap => ⟨(prepared s n).store, outer s, [.frame 0 (outer s) [.trap]]⟩
  | .done => ⟨(prepared s n).store, outer s, [.trap]⟩

def advance (n : Nat) : Phase → Option Phase
  | .invoke => some (.body n)
  | .body (k + 1) => some (.body k)
  | .body 0 => some .labelTrap
  | .labelTrap => some .frameTrap
  | .frameTrap => some .done
  | .done => none

def rank (n : Nat) : Phase → Nat
  | .invoke => n + 4
  | .body k => k + 3
  | .labelTrap => 2
  | .frameTrap => 1
  | .done => 0

inductive Stop where
  | trapped | fuelLimit
  deriving DecidableEq

/-- This structured family prepares successfully; fuel bounds execution/observation only. -/
def run (n : Nat) : Nat → Phase → Phase × Stop
  | 0, p => (p, .fuelLimit)
  | fuel + 1, p => match advance n p with
    | none => (p, .trapped)
    | some q => run n fuel q
end Silmaril.Wasm.V1.SOS.TrapStart
