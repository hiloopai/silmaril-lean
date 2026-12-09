module

public import Silmaril.Machine.BPF.Safety.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Safety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Safety
open Extended ISA ISA.Extended
variable {σ : Type} {a : Facts} {s : State σ} {size : Size} {base : Reg} {off : Off}

private theorem addr (h : Covers a s) (ok : inFrame size base off) :
    address s.regs base off = .ok (stackAddress off) := by
  have hb := (of_decide_eq_true ok).1
  subst base
  have get : s.regs.get 10 = .ok (framePointer 0) := by
    unfold Registers.get
    rw [h.fp]
    rfl
  simp only [address, get]
  rfl

private theorem span (ok : inFrame size base off) (aligned : Bool) :
    checkSpan aligned size (stackAddress off) = .ok () := by
  obtain ⟨_, _, hi, align⟩ := of_decide_eq_true ok
  have limit : frameBase 0 + frameSize ≤ 2^64 := by decide
  have bound : ¬ (stackAddress off).toNat + bytes size > 2^64 := by omega
  simp [checkSpan, bound, align]
  rfl

private theorem fold_some (f : Word → Nat → Option Word) (xs : List Nat) (w : Word)
    (total : ∀ i ∈ xs, ∀ v, ∃ x, f v i = some x) : ∃ x, xs.foldlM f w = some x := by
  induction xs generalizing w with
  | nil => exact ⟨w, rfl⟩
  | cons i xs ih =>
    obtain ⟨v, hv⟩ := total i (.head _) w
    simpa [List.foldlM_cons, hv] using ih v (fun j hj => total j (.tail i hj))

theorem load_ok (h : Covers a s) {dst : Reg} (ok : a.canLoad size dst base off) (cfg : Config) :
    dst.toNat < 10 ∧ address s.regs base off = .ok (stackAddress off) ∧
      ∃ w, s.world.memory.load cfg.host cfg.aligned size (stackAddress off) = .ok w := by
  simp only [Facts.canLoad, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨valid, inside⟩, init⟩ := ok
  refine ⟨valid, addr h inside, ?_⟩
  have read : ∃ w, readWord cfg.host (bytes size)
      (fun i => (s.world.memory ((stackAddress off).toNat + i)).byte?) = some w := by
    unfold readWord
    apply fold_some
    intro i hi v
    obtain ⟨b, hb⟩ := h.written _ (init _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
    simp [hb]
  obtain ⟨w, hw⟩ := read
  exact ⟨w, by simp [Memory.load, span inside, hw]; rfl⟩

theorem store_ok (h : Covers a s) (ok : inFrame size base off) (cfg : Config) (w : Word) :
    address s.regs base off = .ok (stackAddress off) ∧
    ∃ m, s.world.memory.store cfg.host cfg.aligned size (stackAddress off) w = .ok m ∧
      Covers (a.store size off) (State.withMemory { s with pc := s.pc + 1 } m) := by
  refine ⟨addr h ok, ?_⟩
  obtain ⟨_, lo, hi, _⟩ := of_decide_eq_true ok
  have perms : (List.range (bytes size)).all
      (fun i => (s.world.memory ((stackAddress off).toNat + i)).writable) := by
    rw [List.all_eq_true]
    intro i hi'
    have := List.mem_range.mp hi'
    exact h.writable _ (by omega) (by omega)
  have stored : ∃ m, s.world.memory.store cfg.host cfg.aligned size (stackAddress off) w = .ok m := by
    simp [Memory.store, span ok, perms]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := stored
  refine ⟨m, hm, by simp [Facts.store, Facts.advance, State.withMemory, h.pc],
    h.top, h.fp, h.ready, ?_, ?_⟩
  · intro i hi₁ hi₂
    change (m i).writable
    rw [Extended.store_eq hm]
    unfold Memory.replace
    split
    · rfl
    · exact h.writable i hi₁ hi₂
  · intro i hi'
    change ∃ b, (m i).byte? = some b
    rw [Extended.store_eq hm]
    unfold Memory.replace
    split
    · exact ⟨_, rfl⟩
    · rcases List.mem_append.mp hi' with fresh | old
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp (List.mem_filter.mp fresh).1
        have := List.mem_range.mp hj
        omega
      · exact h.written i old

end Silmaril.Proofs.Machine.BPF.Safety
