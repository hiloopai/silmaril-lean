module

public import Silmaril.Wasm.V1.Execution.Instantiation
public import Silmaril.Wasm.V1.SOS.FrameTrap.Thms

/-! # Actual native preparation and entry for import-free modules without start

Module validity is an explicit proof hypothesis, not an executable validation
claim. This opt-in wrapper delegates allocation and segment initialization to
the existing native prepare? operation, with no fabricated start configuration.
-/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NoStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def admitted (m : Module) : Prop := m.imports = [] ∧ m.start = none

inductive Outcome (H : Type) where
  | admissionFailure
  | preparationFailure
  | ready (prepared : Prepared H)

/-- No caller-supplied imports or host: only native allocation/initialization. -/
def prepare {H : Type} (s : Store H) (m : Module) : Outcome H :=
  if m.imports.isEmpty && m.start.isNone then
    match prepare? s m [] with
    | none => .preparationFailure
    | some p => .ready p
  else .admissionFailure

/-- This is exactly the configuration appearing in native Instantiation. -/
def initial {H : Type} (p : Prepared H) : Config H :=
  ⟨p.store, ⟨[], p.module⟩, p.start⟩

/-- Fuel only bounds observation of the real native entry config, not preparation.
The existing FrameTrap runner retains all residual state and trap/fuel distinctions. -/
def run {H : Type} (fuel : Nat) (p : Prepared H) : Config H × FrameTrap.Stop :=
  FrameTrap.run fuel (initial p)
end Silmaril.Wasm.V1.SOS.NoStart
