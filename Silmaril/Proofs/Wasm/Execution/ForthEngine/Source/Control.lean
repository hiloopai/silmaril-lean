module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Execution
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Layout

/-! # Control faults are impossible in assembled code -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

variable {p : Program} {r : Resident} {s : State} {t : Machine.State}
  {b : Bounds} {env : Machine.Env} {e : Status}

private abbrev safe (st : Status) := st ≠ .badPC ∧ st ≠ .badOp

private theorem calculate_safe {op : Op} {imm : Cell} {xs : List Cell}
    (h : calculate op imm xs = .error e) : safe e := by
  unfold calculate at h
  split at h
  · cases he : Silmaril.Calculi.Forth.Variants.Signed.apply _ xs <;> rw [he] at h <;>
      cases h; simp [safe]
  · split at h <;> try contradiction
    · unfold Machine.quotient at h
      split at h <;> (try split at h) <;> cases h <;> simp [safe]
    · unfold Machine.remainder at h
      split at h <;> cases h; simp [safe]
    · cases h; simp [safe]

private theorem data_safe {a : Action} {xs : List Cell} (h : dataStep b env a xs = .error e) :
    safe e := by
  unfold dataStep at h
  cases he : calculate a.op a.imm xs with
  | error e => rw [he] at h; cases h; exact calculate_safe he
  | ok ys =>
    rw [he] at h
    change checkGrowth b env xs.length ys = .error e at h
    unfold checkGrowth at h
    split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> simp [safe]

private theorem preflight_safe {n : Cell} (h : Machine.preflight b env t n = .error e) :
    safe e := by
  simp only [Machine.preflight] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simp [safe]

private theorem step_control (l : Layout p r) (h : Related r s t) :
    safe (step p b env s).2 := by
  have hf := fetch h.current
  generalize hv : s.current.view = v at hf
  cases hf with
  | ret => simp only [step, openStep, hv]; cases s.saved <;> simp [safe]
  | jump => simp only [step, openStep, hv]; simp [safe]
  | choose => simp only [step, openStep, hv]; cases s.data <;> simp [safe]
  | call _ valid _ =>
    obtain ⟨_, _, hbody, _⟩ := resolved l valid
    simp only [step, openStep, hv, hbody]
    by_cases hr : b.returns.toNat ≤ s.saved.length <;>
      by_cases ha : env.need (s.saved.length + 1) = true <;> simp [hr, ha, safe]
  | @act a k _ hf hk =>
    by_cases ha : a.op = .builtin
    · simp only [step, openStep, hv, ite_eq_left ha]
      cases he : Machine.preflight b env {data := s.data} a.imm with
      | ok => simp [safe]
      | error => exact preflight_safe he
    · simp only [step, openStep, hv, ite_eq_right ha]
      cases he : dataStep b env a s.data with
      | ok => simp [safe]
      | error => exact data_safe he

public theorem run_control (l : Layout p r) (h : Related r s t) (n : Nat) :
    (Machine.run b env n t).2 ≠ .badPC ∧ (Machine.run b env n t).2 ≠ .badOp := by
  change safe (Machine.run b env n t).2
  induction n generalizing s t with
  | zero => simp [Machine.run, safe]
  | succ n ih =>
    have ha := step_agrees l h b env
    have hs := step_control (b := b) (env := env) l h
    rw [ha.1] at hs
    simp only [Machine.run]
    split
    · exact ih ha.2
    · exact hs

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
