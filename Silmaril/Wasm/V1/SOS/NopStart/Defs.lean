module

public import Silmaril.Wasm.V1.SOS.NoStart.Thms

/-! # A real fixed-module native start trace

This is a certified finite trace for one module, not a general start executor.
All stores and instances below are proved to be the exact native prepare? output.
-/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def function : Func := ⟨⟨0⟩, [], [.nop]⟩
def sourceModule : Module := {
  types := [⟨[], []⟩]
  funcs := [function]
  start := some ⟨0⟩ }

def instanceFor {H : Type} (s : Store H) : ModuleInst := {
  types := [⟨[], []⟩]
  funcs := [⟨s.funcs.length⟩] }

def prepared {H : Type} (s : Store H) : Prepared H := {
  store := {s with funcs := s.funcs ++ [.wasm ⟨[], []⟩ (instanceFor s) function]}
  module := instanceFor s
  start := [.invoke ⟨s.funcs.length⟩] }

def outer {H : Type} (s : Store H) : Frame := ⟨[], (prepared s).module⟩

/-- Exact staged residual: invoke; frame/label/nop; frame/label; frame; returned. -/
def state {H : Type} (s : Store H) : Nat → Config H
  | 0 => NoStart.initial (prepared s)
  | 1 => ⟨(prepared s).store, outer s,
      [.frame 0 (outer s) [.label 0 [] [.source .nop]]]⟩
  | 2 => ⟨(prepared s).store, outer s, [.frame 0 (outer s) [.label 0 [] []]]⟩
  | 3 => ⟨(prepared s).store, outer s, [.frame 0 (outer s) []]⟩
  | _ + 4 => ⟨(prepared s).store, outer s, []⟩

inductive Stop where
  | returned | fuelLimit
  deriving DecidableEq

/-- Fuel bounds reductions and a final observation, never preparation or divergence.
No failure/trap is manufactured: preparation and this fixed path succeed by proof. -/
def run {H : Type} (fuel : Nat) (s : Store H) : Config H × Stop :=
  if fuel < 5 then (state s fuel, .fuelLimit) else (state s 4, .returned)
end Silmaril.Wasm.V1.SOS.NopStart
