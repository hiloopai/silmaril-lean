module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Legacy
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Wide

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Vector
open Silmaril.Machine.MachineIR Silmaril.Machine.MachineIR.Plan.Vector
open Silmaril.X86 (Byte)

theorem summarize_sound {op : Op} {q : Summary} (h : summarize op = some q) (s : State) :
    op.eval s = q.eval s := by
  cases op with
  | bir => cases h
  | prim i n =>
    cases i <;> try contradiction
    case simd i =>
      cases h
      exact simd_sound i n s
    case sse2 i =>
      obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sse2_sound he n s
    case packed i =>
      obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact packed_sound he n s

theorem fromBytes_sound {bytes : List Byte} {q : Summary} (h : fromBytes bytes = some q) :
    ∃ op, validate bytes op = true ∧ ∀ s, op.eval s = q.eval s := by
  unfold fromBytes at h
  cases hc : compile bytes with
  | none => simp [hc] at h
  | some op =>
    rw [hc] at h
    exact ⟨op, decide_eq_true hc, summarize_sound h⟩

theorem checkedStep_summary {code : Code} {row : Row} {q : Summary} {s : State}
    (entry : code s.cpu.core.rip = some row) (h : summarize row.op = some q) :
    checkedStep code s = (fetch s).bind fun (_, bytes) =>
      if row.bytes ≠ bytes then .error .changed
      else if validate bytes row.op then .ok (q.eval s)
      else .error .invalid := by
  simp only [checkedStep, checkedWith, entry, summarize_sound h]
  cases fetch s with
  | error => rfl
  | ok pair => cases pair; rfl

theorem run_summary {code : Code} {row : Row} {q : Summary} {s : State} {i : Source}
    (entry : code s.cpu.core.rip = some row) (loaded : fetch s = .ok (i, row.bytes))
    (valid : validate row.bytes row.op = true) (h : fromBytes row.bytes = some q) (k : Nat) :
    run (checkedStep code) (k + 1) s =
      match q.eval s with
      | .error fault => .ok (.error fault)
      | .ok t => run (checkedStep code) k t := by
  have hc : compile row.bytes = some row.op := of_decide_eq_true valid
  rw [fromBytes, hc] at h
  have hs : checkedStep code s = .ok (q.eval s) := by
    simp [checkedStep_summary entry h, loaded, Except.bind, valid]
  rw [run, hs]
  cases q.eval s <;> rfl

theorem retirement_frame {op : Op} {q : Summary} {s t : State}
    (h : summarize op = some q) (retired : op.eval s = .ok t) :
    t.cpu.core.rip = next s q.length ∧ t.cpu.core.flags = s.cpu.core.flags ∧
    t.cpu.core.fsBase = s.cpu.core.fsBase ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  rw [summarize_sound h, Summary.eval] at retired
  cases hw : q.effect.compute s q.length with
  | error => rw [hw] at retired; cases retired
  | ok w =>
    rw [hw] at retired
    cases retired
    cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Proofs.Machine.MachineIR.Plan.Vector
