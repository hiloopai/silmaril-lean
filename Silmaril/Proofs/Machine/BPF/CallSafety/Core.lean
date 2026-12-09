module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Proofs.Machine.BPF.CallSafety.State
import Silmaril.Proofs.Machine.BPF.CallSafety.Memory

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {σ : Type} {a : Facts} {s : State σ} {bs : List Facts}

private theorem load (cfg : Config) (h : Covers a s) {size : Size} {dst src : Reg} {off : Off}
    (ok : a.load size dst src off = some bs) :
    bs = [a.write dst .word] ∧ dst.toNat < 10 ∧ ∃ addr x,
      address s.regs src off = .ok addr ∧ s.world.memory.load cfg.host cfg.aligned size addr = .ok x := by
  unfold Facts.load at ok
  split at ok <;> simp at ok
  rename_i n tag
  obtain ⟨⟨valid, ready, inside⟩, rfl⟩ := ok
  obtain ⟨v, get⟩ := h.base.ready src ready
  have reg := kind h get
  rw [tag] at reg
  obtain ⟨x, hx⟩ := region_load cfg reg inside
  exact ⟨rfl, valid, _, x, by simp only [address, get]; rfl, hx⟩

private def Next (bs : List Facts) (r : StepResult σ) : Prop :=
  ∃ t, r = .next t ∧ ∃ b ∈ bs, Covers b t

private theorem nullJump (cfg : Config) (h : Covers a s) {op : Cond} {r : Reg} {off : Off}
    {n : Nat} (ready : r ∈ a.base.ready) (tag : a.kind r = .nullable n)
    (test : op = .eq ∨ op = .ne) :
    Next [a.branch r n (op == .eq) (1 + off.toInt), a.branch r n (op == .ne) 1]
      (coreStep cfg (.jump .w64 op r (.imm 0) off) s) := by
  obtain ⟨v, get⟩ := h.base.ready r ready
  have eq : Extended.compare .w64 .eq v 0 = (v == 0) := by simp [Extended.compare, bits]; rfl
  have ne : Extended.compare .w64 .ne v 0 = (v != 0) := by simp [Extended.compare, bits]; rfl
  have zero : (0 : Imm).signExtend 64 = 0 := rfl
  simp only [coreStep, execCore, get, Registers.source, zero, Int.add_assoc, bind, Except.bind]
  by_cases taken : Extended.compare .w64 op v 0 = true
  · rw [ite_eq_left taken]
    refine ⟨_, rfl, _, .head _, branch h get tag _ ?_ _⟩
    rcases test with rfl | rfl
    · rw [eq] at taken; simpa using taken
    · rw [ne] at taken; simpa using taken
  · rw [ite_eq_right taken]
    refine ⟨_, rfl, _, .tail _ (.head _), branch h get tag _ ?_ _⟩
    rcases test with rfl | rfl
    · rw [eq] at taken; simpa using taken
    · rw [ne] at taken; simpa using taken

theorem specialized (cfg : Config) (h : Covers a s) {i : Core}
    (ok : specialize a i = some bs) :
    ∃ t, coreStep cfg i s = .next t ∧ ∃ b ∈ bs, Covers b t := by
  unfold specialize at ok
  split at ok
  · simp at ok
    obtain ⟨⟨valid, ready⟩, rfl⟩ := ok
    obtain ⟨v, get, hv⟩ := source h ready
    have mov : alu .w64 .mov 0 v = v := by simp [alu, aluBits, bits]
    simp only [coreStep, execCore, ↓reduceIte, get, State.write,
      ite_eq_right (Nat.not_le_of_gt valid), bind, Except.bind, pure, Except.pure, mov]
    exact ⟨_, rfl, _, .head _, write h valid hv 1⟩
  · simp at ok
    obtain ⟨valid, rfl⟩ := ok
    simp only [coreStep, execCore, resolve, State.write, ite_eq_right (Nat.not_le_of_gt valid)]
    exact ⟨_, rfl, _, .head _, write h valid (k := .exact _) rfl 2⟩
  · split at ok <;> simp at ok
    rename_i n tag
    obtain ⟨⟨ready, rfl, test⟩, rfl⟩ := ok
    exact nullJump cfg h ready tag test
  · obtain ⟨rfl, valid, addr, x, ha, hx⟩ := load cfg h ok
    simp only [coreStep, execCore, ha, hx, State.write,
      ite_eq_right (Nat.not_le_of_gt valid), bind, Except.bind]
    exact ⟨_, rfl, _, .head _, write h valid (k := .word) True.intro 1⟩
  · obtain ⟨rfl, valid, addr, x, ha, hx⟩ := load cfg h ok
    simp only [coreStep, execCore, ha, hx, State.write,
      ite_eq_right (Nat.not_le_of_gt valid), bind, Except.bind]
    exact ⟨_, rfl, _, .head _, write h valid (k := .word) True.intro 1⟩
  · contradiction

end Silmaril.Proofs.Machine.BPF.CallSafety
