module

public import Silmaril.Machine.BPF.Safety.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Safety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Safety
open Extended ISA ISA.Extended
variable {σ : Type} {a : Facts} {s : State σ}

theorem start (world : World σ) (ctx : Word) : Covers entry (initial world ctx) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, by simp [entry]⟩
  · intro r hr
    simp [entry] at hr
    rcases hr with rfl | rfl
    · exact ⟨ctx, rfl⟩
    · exact ⟨framePointer 0, rfl⟩
  · intro i lo hi
    simp [initial, Memory.frame, Memory.replace, lo, hi, Cell.writable]

theorem source (h : Covers a s) {src : Source} (ok : a.source src) :
    ∃ w, s.regs.source src = .ok w := by
  cases src with
  | imm v => exact ⟨_, rfl⟩
  | reg r => exact h.ready r (of_decide_eq_true ok)

theorem advance (h : Covers a s) (k : Int) :
    Covers (a.advance k) { s with pc := s.pc + k } :=
  ⟨by simp [Facts.advance, h.pc], h.top, h.fp, h.ready, h.writable, h.written⟩

theorem write (h : Covers a s) {dst : Reg} (valid : dst.toNat < 10) (v : Word) (k : Int) :
    Covers (a.write dst k) { s with pc := s.pc + k, regs := s.regs.put dst v } := by
  have notFp : (10 : Reg) ≠ dst := by intro he; subst dst; contradiction
  refine ⟨by simp [Facts.write, Facts.advance, h.pc], h.top, ?_, ?_, h.writable, h.written⟩
  · simp only [Registers.put, ite_eq_right notFp, h.fp]
  intro r hr
  by_cases same : r = dst
  · subst r
    exact ⟨v, by simp [Registers.get, Registers.put, show ¬ dst.toNat > 10 by omega]⟩
  have old : r ∈ a.ready := by
    simp only [Facts.write] at hr
    split at hr <;> simpa [same] using hr
  simpa [Registers.get, Registers.put, same] using h.ready r old

theorem packet (h : Covers a s) (v : Word) :
    Covers a.packet { s with pc := s.pc + 1, regs := s.regs.returned v } := by
  refine ⟨by simp [Facts.packet, Facts.advance, h.pc], h.top, h.fp, ?_, h.writable, h.written⟩
  intro r hr
  simp only [Facts.packet, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hr
  rcases hr with rfl | ⟨old, kept⟩
  · exact ⟨v, rfl⟩
  have nz : r ≠ 0 := by intro e; subst r; contradiction
  simpa only [Registers.get, Registers.returned, ite_eq_right nz,
    ite_eq_right (show ¬ r.toNat ≤ 5 by omega)] using h.ready r old

end Silmaril.Proofs.Machine.BPF.Safety
