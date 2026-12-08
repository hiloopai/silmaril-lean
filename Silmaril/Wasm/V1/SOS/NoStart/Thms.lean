module

public import Silmaril.Wasm.V1.SOS.NoStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NoStart

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NoStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem ready_iff {H : Type} {s : Store H} {m : Module} {p : Prepared H} :
    prepare s m = .ready p ↔ admitted m ∧ prepare? s m [] = some p := Proofs.ready_iff

theorem failure_iff {H : Type} {s : Store H} {m : Module} :
    prepare s m = .preparationFailure ↔ admitted m ∧ prepare? s m [] = none :=
  Proofs.failure_iff

/-- Failure has no relational instantiation, not a native trap or returned store. -/
theorem failure_no_instantiation {H : Type} (host : HostSemantics H)
    {s after : Store H} {m : Module} {module : ModuleInst} {outcome : Result}
    (hf : prepare s m = .preparationFailure) :
    ¬ Instantiation host s m [] after module outcome := Proofs.failure_no_instantiation host hf

/-- Exact existing native relation: no host or store well-formedness assumptions.
Module validity remains explicit, and prepare? owns every allocation/segment write. -/
theorem instantiation_iff {H : Type} (host : HostSemantics H) {s after : Store H}
    {m : Module} {p : Prepared H} {module : ModuleInst} {outcome : Result}
    (hv : Validation.ModuleValid m) (hp : prepare s m = .ready p) :
    Instantiation host s m [] after module outcome ↔
      after = p.store ∧ module = p.module ∧ outcome = .values [] :=
  Proofs.instantiation_iff host hv hp

/-- The real initial config has exactly the prepared store and module frame, no locals or code. -/
theorem initial_eq {H : Type} {s : Store H} {m : Module} {p : Prepared H}
    (hp : prepare s m = .ready p) : initial p = ⟨p.store, ⟨[], p.module⟩, []⟩ := by
  obtain ⟨⟨_, hs⟩, hp⟩ := ready_iff.mp hp
  simp [initial, Proofs.start_empty hs hp]

/-- Connect the actual native entry to the already certified FrameTrap finite trace. -/
theorem run_sound {H : Type} (host : HostSemantics H) (fuel : Nat) (p : Prepared H) :
    Steps host (initial p) (run fuel p).1 := FrameTrap.run_sound host fuel (initial p)

/-- No synthetic start is inserted: positive fuel only observes the empty native entry. -/
theorem entry_return {H : Type} {s : Store H} {m : Module} {p : Prepared H}
    (hp : prepare s m = .ready p) (fuel : Nat) :
    run (fuel + 1) p = (⟨p.store, ⟨[], p.module⟩, []⟩, .returned) := by
  unfold run
  rw [initial_eq hp]
  rfl

end Silmaril.Wasm.V1.SOS.NoStart
