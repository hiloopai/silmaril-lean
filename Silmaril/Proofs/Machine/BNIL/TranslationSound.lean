module

public import Silmaril.Machine.BNIL.VeIR.Thms
public import Silmaril.Proofs.Machine.BNIL.SailSound
import Silmaril.Proofs.Machine.BNIL.Scope
import Silmaril.Proofs.Machine.BNIL.VeIRSound

public section

namespace Silmaril.Machine.BNIL.TranslationSound

open SailIR (SailRunResult TrialObservation)
open VeIRCore (VeIRModule WireResult exec decodeWire)
open Silmaril.Proofs.Machine.BNIL.Simulation (root_covered)
open Silmaril.Proofs.Machine.BNIL.VeIRSound (translate_ok)

variable {p : Program} {layout : MemoryLayout} {calls : List Invocation}
  {cap sourceFuel fuel : Nat} {m : VeIRModule} {r : SailRunResult} {msg : String}

/-- Recover a source witness from the executable Sail result. The two reference
    snapshots reduce to the same region traversal. -/
private theorem source_of_sail_ok
    (sail : SailIR.execInvocations (Sail.compile p) layout calls (.empty layout) sourceFuel = .ok r) :
    ∃ result, runInvocations p layout calls {} sourceFuel = .ok result ∧
      r.returns = result.returns ∧ r.state.trace = result.state.trace ∧
      r.state.snapshot.toList = VeIRCore.expectedSnapshot layout result.state.memory := by
  have h := SailSound.sail_trial_equiv p layout calls sourceFuel
  rw [sail] at h
  cases src : runInvocations p layout calls {} sourceFuel with
  | error e => rw [src] at h; contradiction
  | ok result =>
    rw [src] at h
    exact ⟨result, rfl, by simpa only [Except.map, Except.ok.injEq, SailRunResult.observe,
      SailSound.observe, TrialObservation.mk.injEq, SailSound.expectedSnapshot,
      VeIRCore.expectedSnapshot] using h⟩

/-- On success, it suffices to provision space for the actual Sail trace. -/
theorem veir_of_sail_ok (lowered : VeIR.lower p layout calls cap = .ok m)
    (sail : SailIR.execInvocations (Sail.compile p) layout calls (.empty layout) sourceFuel = .ok r)
    (room : r.state.trace.size ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    (exec m fuel >>= decodeWire layout calls cap) =
      .ok (false, r.returns, r.state.snapshot.toList, r.state.trace) := by
  obtain ⟨result, src, returns, trace, bytes⟩ := source_of_sail_ok sail
  rw [trace] at room
  rw [returns, bytes, trace]
  exact VeIR.runInvocations_ok lowered src room budget

/-- A semantic Sail error produces a decodable application trap. The error
    carries no memory or trace, so only the flag is specified. -/
theorem veir_of_sail_trap (lowered : VeIR.lower p layout calls cap = .ok m)
    (sail : SailIR.execInvocations (Sail.compile p) layout calls (.empty layout) sourceFuel = .error msg)
    (semantic : msg ≠ "instruction budget exhausted")
    (room : calls.length * sourceFuel ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel) :
    ∃ returns bytes events,
      (exec m fuel >>= decodeWire layout calls cap) = .ok (true, returns, bytes, events) :=
  VeIR.runInvocations_trap lowered
    ((SailSound.sail_trial_trap_iff p layout calls sourceFuel msg).mp sail) semantic room budget

/-- Lowering already checks program validity, the layout and each external
    signature. The additional check for the Sail C backend is its vector limit. -/
theorem sail_checked_iff (lowered : VeIR.lower p layout calls cap = .ok m) (sourceFuel : Nat) :
    Sail.emitChecked p layout [calls] sourceFuel =
      .ok (Sail.renderProgram (Sail.compile p) layout sourceFuel ++ Sail.harness layout [calls]) ↔
    layout.totalSize < 2^31 := by
  rw [SailSound.emitChecked_iff]
  refine ⟨fun h => h.2.2.1, fun fits => ?_⟩
  unfold VeIR.lower at lowered
  obtain ⟨valid, _, _, checked, sites, _⟩ := translate_ok lowered
  refine ⟨checked, valid, fits, ?_, rfl⟩
  intro trial ht call hc
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨covered, arity⟩ := root_covered sites hi
  refine ⟨Sail.compileFn _, ?_, arity⟩
  exact (Array.getElem?_map ..).trans (congrArg (Option.map Sail.compileFn) covered.lookup)

/-- A single Sail trial agrees with the decoded VeIR result. Success includes
    every observation. Neither a decoder failure nor a target execution error
    counts as a trap. -/
@[expose] def Agree (sail : Except String (List TrialObservation))
    (veir : Except String WireResult) : Prop :=
  match sail with
  | .ok [t] => veir = .ok (false, t.returns, t.snapshot, t.trace)
  | .ok _ => False
  | .error e => e ≠ "instruction budget exhausted" ∧
      ∃ returns bytes events, veir = .ok (true, returns, bytes, events)

/-- The two executable printer inputs agree without assuming either target's
    outcome. Static trace space covers both completion and semantic failure.
    The equalities identify the inputs to the printers, leaving serialization
    and external execution outside the theorem. -/
theorem translation_sound (lowered : VeIR.lower p layout calls cap = .ok m)
    (room : calls.length * sourceFuel ≤ cap)
    (budget : VeIR.fuelBound m calls sourceFuel ≤ fuel)
    (complete : runInvocations p layout calls {} sourceFuel ≠ .error "instruction budget exhausted") :
    VeIR.emit p layout calls cap = .ok (VeIR.print m) ∧
    (Sail.emitChecked p layout [calls] sourceFuel =
      .ok (Sail.renderProgram (Sail.compile p) layout sourceFuel ++ Sail.harness layout [calls]) ↔
      layout.totalSize < 2^31) ∧
    Agree (SailIR.execTrials (Sail.compile p) layout [calls] sourceFuel)
      (exec m fuel >>= decodeWire layout calls cap) := by
  refine ⟨by rw [VeIR.emit, lowered]; rfl, sail_checked_iff lowered sourceFuel, ?_⟩
  rw [SailIR.execTrials, List.mapM_cons, List.mapM_nil]
  cases sail : SailIR.execInvocations (Sail.compile p) layout calls (.empty layout) sourceFuel with
  | ok r =>
    obtain ⟨result, src, _, trace, _⟩ := source_of_sail_ok sail
    have fits := Nat.le_trans (VeIR.trace_bound lowered src) room
    rw [← trace] at fits
    exact veir_of_sail_ok lowered sail fits budget
  | error msg =>
    have semantic : msg ≠ "instruction budget exhausted" := by
      intro h
      subst msg
      exact complete ((SailSound.sail_trial_trap_iff ..).mp sail)
    exact ⟨semantic, veir_of_sail_trap lowered sail semantic room budget⟩

end Silmaril.Machine.BNIL.TranslationSound
