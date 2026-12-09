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

/-- A named allocation preserves every existing entry and selects exactly
    the requested key. In particular, no SSA string can name an anonymous
    temporary or the frame register, even when found in an earlier slot. -/
theorem slot_spec {before after : Array (Option Binding)} {key : Binding} {i : Nat}
    (ok : (slot key).run before = .ok (i, after)) :
    after[i]? = some (some key) ∧ ∀ j, j < before.size → after[j]? = before[j]? := by
  unfold slot intern StateT.run at ok
  cases found : before.findIdx? (· == some key) with
  | some j =>
    rw [found] at ok
    cases ok
    obtain ⟨lt, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨by rw [Array.getElem?_eq_getElem lt, eq_of_beq eq], fun _ _ => rfl⟩
  | none =>
    rw [found] at ok
    cases ok
    refine ⟨by simp, ?_⟩
    intro j lt
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]

/-- Loads always allocate beyond all prior keys, including other loads. -/
theorem freshLoad_spec {before after : Array (Option Binding)} {i : Nat}
    (ok : freshLoad.run before = .ok (i, after)) :
    i = before.size ∧ after[i]? = some none ∧
    ∀ j, j < before.size → after[j]? = before[j]? := by
  cases ok
  refine ⟨rfl, by simp, ?_⟩
  intro j lt
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]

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
