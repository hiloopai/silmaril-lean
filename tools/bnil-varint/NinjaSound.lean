module

public import NinjaImport
public import Silmaril.Machine.BNIL.Ninja.Thms
public import Silmaril.Proofs.Machine.BNIL.Ninja.Backends

public section

namespace BnilVarint
open Silmaril.Machine.BNIL Ninja

variable {tier : Tier} {root : Lean.Json} {src : Lift} {p : Program}
  {l : MemoryLayout} {call : Invocation} {calls : List Invocation} {s : State}
  {result : Except String RunResult}

/-- The certificate concerns the two trees actually returned for the same
    JSON value and tier. No execution or input vector is consulted. -/
theorem checkedImport_spec (checked : checkedImport tier root = .ok (src, p)) :
    decodeLift tier root = .ok src ∧ importTier tier root = .ok p ∧
    src.safe = true ∧ src.emit = p := by
  unfold checkedImport at checked
  cases dec : decodeLift tier root with
  | error => rw [dec] at checked; contradiction
  | ok lift =>
    rw [dec] at checked
    cases imp : importTier tier root with
    | error => simp [imp, bind, Except.bind] at checked
    | ok program =>
      simp only [imp, bind, Except.bind, certify] at checked
      by_cases safe : lift.safe = true
      · by_cases eq : lift.emit = program
        · simp only [safe, eq, ↓reduceIte] at checked
          cases checked
          exact ⟨rfl, rfl, safe, eq⟩
        · simp only [safe, eq, ↓reduceIte] at checked
          contradiction
      · simp only [safe] at checked
        contradiction

theorem checkedImport_run {out : Except String (UInt64 × State)}
    (checked : checkedImport tier root = .ok (src, p))
    (valid : l.valid = true) (ran : Exec src l call s out) :
    out ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, run p l call.tag call.target call.args s fuel = out := by
  obtain ⟨_, _, safe, rfl⟩ := checkedImport_spec checked
  exact exec_sound safe valid ran

/-- Preservation for arbitrary invocation lists on the actual successful
    import, including existing bytes and trace in the initial state. -/
theorem checkedImport_sound (checked : checkedImport tier root = .ok (src, p))
    (valid : l.valid = true) (ran : Execs src l calls s result) :
    importTier tier root = .ok p ∧ result ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, runInvocations p l calls s fuel = result := by
  obtain ⟨_, imp, safe, rfl⟩ := checkedImport_spec checked
  exact ⟨imp, execs_sound safe valid ran⟩

/-- From a fresh source execution directly to the two executable targets.
    The existential threshold precedes all target budget and capacity choices. -/
theorem checkedImport_targets (checked : checkedImport tier root = .ok (src, p))
    (valid : l.valid = true) (ran : Execs src l calls {} result) :
    ∃ n, ∀ sourceFuel ≥ n, ∀ {cap : Nat} {m : VeIRCore.VeIRModule} {fuel : Nat},
      VeIR.lower p l calls cap = .ok m →
      calls.length * sourceFuel ≤ cap →
      VeIR.fuelBound m calls sourceFuel ≤ fuel →
      Targets p l calls result sourceFuel cap m fuel :=
  backends_of_eventual (checkedImport_sound checked valid ran).2

end BnilVarint
