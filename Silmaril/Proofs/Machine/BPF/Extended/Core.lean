module

public import Silmaril.Machine.BPF.Extended.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Extended
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {σ : Type}

private theorem bind_ok {α β : Type} (x : Check α) (f : α → Check β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem store_eq {m t : Memory} {order : Endian} {aligned : Bool}
    {size : Size} {addr value : Word} (h : m.store order aligned size addr value = .ok t) :
    t = m.replace addr.toNat (bytes size)
      (fun i => .rw (byteAt value (lane order (bytes size) i))) := by
  unfold Memory.store at h
  rw [bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    rfl

theorem frame_other (m : Memory) (cell : Cell) {a b offset : Nat}
    (different : a ≠ b) (within : offset < frameSize) :
    m.frame a cell (frameBase b + offset) = m (frameBase b + offset) := by
  unfold Memory.frame Memory.replace
  apply ite_eq_right
  unfold frameBase frameSize at *
  omega

theorem alu_zero_divisor (w : Width) (x : Word) :
    alu w .div x 0 = 0 ∧ alu w .sdiv x 0 = 0 ∧
    alu w .mod x 0 = (x.setWidth (bits w)).setWidth 64 ∧
    alu w .smod x 0 = (x.setWidth (bits w)).setWidth 64 := by
  simp [alu, aluBits, BitVec.sdiv_zero]

theorem alu32_bound (op : Alu) (x y : Word) : (alu .w32 op x y).toNat < 2^32 := by
  unfold alu
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  exact BitVec.isLt _

private def view (s : State σ) := (s.world.shared, s.world.packet)

private theorem write_view {s t : State σ} {r : Reg} {v : Word}
    (h : s.write r v = .ok t) : view t = view s := by
  unfold State.write at h
  split at h
  · contradiction
  · cases h
    rfl

private theorem enter_view {s t : State σ} {rel : Imm}
    (h : enter s rel = .ok t) : view t = view s := by
  simp only [enter] at h
  split at h
  · contradiction
  · cases h
    rfl

private theorem leave_view (s : State σ) (v : Word) : view (leave s v).state = view s := by
  unfold leave
  split <;> rfl

private theorem packet_view (s : State σ) (size : SmallSize) (off : Imm) :
    view (packetLoad s size off).state = view s := by
  simp only [packetLoad]
  split
  · rfl
  · rw [leave_view]
    rfl

private theorem atomic_view {cfg : Config} {w : Width} {op : Atomic} {base src : Reg}
    {off : Off} {s t : State σ} (h : atomic cfg w op base src off s = .ok t) :
    view t = view s := by
  simp only [atomic, bind_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, mem, _, rest⟩ := h
  split at rest
  · cases rest
    rfl
  · exact write_view (s := s.withMemory mem) rest

private theorem exec_view (cfg : Config) (i : Core) (s : State σ) (r : StepResult σ)
    (h : execCore cfg i s = .ok r) : view r.state = view s := by
  cases i <;> simp only [execCore, bind_ok] at h
  case movsx =>
    split at h
    · contradiction
    · simp only [bind_ok] at h
      obtain ⟨_, _, t, ht, hr⟩ := h
      cases hr
      exact write_view (s := { s with pc := s.pc + 1 }) ht
  case wide =>
    split at h
    · simp only [bind_ok] at h
      obtain ⟨t, ht, hr⟩ := h
      cases hr
      exact write_view (t := t) ht
    · contradiction
  all_goals
    repeat' (guard_hyp h : ∃ _, _; obtain ⟨_, hx, h⟩ := h)
    cases h
    first
    | rfl
    | exact write_view (s := { s with pc := s.pc + 1 }) hx
    | exact atomic_view (s := { s with pc := s.pc + 1 }) hx
    | exact enter_view hx
    | apply leave_view
    | apply packet_view
    | split <;> rfl

theorem coreStep_preserves (cfg : Config) (i : Core) (s : State σ) :
    (coreStep cfg i s).state.world.shared = s.world.shared ∧
      (coreStep cfg i s).state.world.packet = s.world.packet := by
  unfold coreStep
  cases h : execCore cfg i s with
  | error e => exact ⟨rfl, rfl⟩
  | ok r => exact Prod.mk.inj (exec_view cfg i s r h)

end Silmaril.Proofs.Machine.BPF.Extended
