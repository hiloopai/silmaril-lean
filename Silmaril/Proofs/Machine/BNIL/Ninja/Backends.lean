module

public import Silmaril.Proofs.Machine.BNIL.TranslationSound

public section

namespace Silmaril.Machine.BNIL.Ninja

open VeIRCore (VeIRModule exec decodeWire)

/-- Both targets are compared to the exported lift's outcome. A successful
    execution observes returns, the ordered memory events, and every byte
    including initialization in layout order. On failure Sail returns the same
    error and VeIR must decode a set trap flag, with no other fields specified.
    The text equalities identify the inputs to both printers. -/
@[expose] def Targets (p : Program) (l : MemoryLayout) (calls : List Invocation)
    (out : Except String RunResult) (sourceFuel cap : Nat) (m : VeIRModule) (fuel : Nat) : Prop :=
  let expected := out.map fun r => [SailSound.observe l r]
  SailIR.execTrials (Sail.compile p) l [calls] sourceFuel = expected ∧
  TranslationSound.Agree expected (exec m fuel >>= decodeWire l calls cap) ∧
  VeIR.emit p l calls cap = .ok (VeIR.print m) ∧
  (Sail.emitChecked p l [calls] sourceFuel =
    .ok (Sail.renderProgram (Sail.compile p) l sourceFuel ++ Sail.harness l [calls]) ↔
    l.totalSize < 2^31)

theorem backends_of_eventual {p : Program} {l : MemoryLayout} {calls : List Invocation}
    {out : Except String RunResult}
    (completed : out ≠ .error "instruction budget exhausted" ∧
      ∃ n, ∀ fuel ≥ n, runInvocations p l calls {} fuel = out) :
    ∃ n, ∀ sourceFuel ≥ n, ∀ {cap : Nat} {m : VeIRModule} {fuel : Nat},
      VeIR.lower p l calls cap = .ok m →
      calls.length * sourceFuel ≤ cap →
      VeIR.fuelBound m calls sourceFuel ≤ fuel →
      Targets p l calls out sourceFuel cap m fuel := by
  obtain ⟨semantic, n, stable⟩ := completed
  refine ⟨n, ?_⟩
  intro sourceFuel enough cap m fuel lowered room budget
  have core := stable sourceFuel enough
  have sail : SailIR.execTrials (Sail.compile p) l [calls] sourceFuel =
      out.map fun r => [SailSound.observe l r] := by
    rw [SailSound.sail_trials_equiv, List.mapM_cons, List.mapM_nil, core]
    cases out <;> rfl
  obtain ⟨veirText, sailText, agree⟩ := TranslationSound.translation_sound lowered room budget
    (by rw [core]; exact semantic)
  rw [sail] at agree
  exact ⟨sail, agree, veirText, sailText⟩

end Silmaril.Machine.BNIL.Ninja
