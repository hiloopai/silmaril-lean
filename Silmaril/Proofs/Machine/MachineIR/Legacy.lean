module

public import Silmaril.Machine.MachineIR.LambdaSSA
import Silmaril.Proofs.Machine.MachineIR.Sound

public section
namespace Silmaril.Proofs.Machine.MachineIR
open Silmaril.Machine.MachineIR

private theorem lookup_legacy (t : Table) (ok : legacyTable t = true)
    {pc : Silmaril.X86.Word} {r : Row} (got : lookup t pc = some r) : legacyRow r = true := by
  induction t with
  | nil => cases got
  | cons head rest ih =>
    obtain ⟨addr, row⟩ := head
    simp only [legacyTable, List.all_cons, Bool.and_eq_true] at ok
    simp only [lookup] at got
    split at got
    · cases got; exact ok.1
    · exact ih ok.2 got

theorem legacy_retirement (r : Row) (valid : legacyRow r = true) {s t : State}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat r.bytes.length = some r.bytes)
    (hr : r.op.eval s = .ok t) :
    X86.Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  simp only [legacyRow, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at valid
  rcases valid with ⟨⟨i, n⟩, hd, hn, he⟩ | ⟨⟨i, n⟩, hd, hn, he⟩
  · dsimp only at hn he
    subst n
    exact integer_retirement loaded hd (by rwa [he])
  · dsimp only at hn he
    subst n
    exact simd_retirement loaded hd (by rwa [he])

private theorem checked_legacy (table : Table) (ok : legacyTable table = true) {s t : State}
    (hr : checkedStep (lookup table) s = .ok (.ok t)) :
    X86.Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  unfold checkedStep checkedWith at hr
  split at hr
  · cases hr
  · rename_i row found
    split at hr
    · cases hr
    · rename_i i bytes got
      split at hr
      · cases hr
      · rename_i same
        have eq := not_ne_iff.mp same
        split at hr
        · exact legacy_retirement row (lookup_legacy table ok found)
            (by rw [eq]; exact (fetch_exact got).2) (Except.ok.inj hr)
        · cases hr

theorem run_legacy (table : Table) (valid : legacyTable table = true)
    (k : Nat) {s t : State} (hr : run (checkedStep (lookup table)) k s = .ok (.ok t)) :
    Silmaril.Machine.Execution.run X86.Str9FsXN.step k s.legacy = some t.legacy ∧
      t.cpu.mxcsr = s.cpu.mxcsr := by
  induction k generalizing s with
  | zero => cases hr; exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [run] at hr
    split at hr
    · cases hr
    · cases hr
    · rename_i u hs
      obtain ⟨hstep, hm⟩ := checked_legacy table valid hs
      obtain ⟨hrest, hn⟩ := ih hr
      rw [Silmaril.Machine.Execution.run_succ, hstep]
      exact ⟨hrest, hn.trans hm⟩

end Silmaril.Proofs.Machine.MachineIR
