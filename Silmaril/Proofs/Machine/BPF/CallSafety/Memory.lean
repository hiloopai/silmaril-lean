module

public import Silmaril.Machine.BPF.CallSafety.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA
variable {σ : Type} {m : Memory} {v : Word} {n : Nat}

private theorem initial_region {w : World σ} (h : Region w.memory v n) :
    Region (initial w v).world.memory v n := by
  refine { h with readable := ?_ }
  intro i hi
  have sep := h.separate
  have outside : ¬ (frameBase 0 ≤ v.toNat + i ∧
      v.toNat + i < frameBase 0 + maxFrames * frameSize) := by omega
  have out : ¬ (frameBase 0 ≤ v.toNat + i ∧ v.toNat + i < frameBase 0 + frameSize) := by
    have : frameSize ≤ maxFrames * frameSize := by decide
    omega
  simpa only [initial, Memory.frame, Memory.replace, ite_eq_right outside, ite_eq_right out] using
    h.readable i hi

theorem initial_kind {w : World σ} {k : Kind} (h : k.holds w.memory v) :
    k.holds (initial w v).world.memory v := by
  cases k with
  | word | exact => exact h
  | region => exact initial_region h
  | nullable => exact h.imp_right initial_region

private theorem read_some (order : Endian) (count : Nat) (get : Nat → Option Byte)
    (h : ∀ i < count, ∃ b, get i = some b) : ∃ x, readWord order count get = some x := by
  unfold readWord
  generalize hx : List.range count = xs
  have sub : ∀ i ∈ xs, i < count := by simp [← hx]
  clear hx
  generalize (0 : Word) = acc
  induction xs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons i xs ih =>
    obtain ⟨b, hb⟩ := h i (sub i (.head _))
    simp only [List.foldlM_cons, hb]
    exact ih (fun j hj => sub j (.tail i hj)) _

theorem region_load (cfg : Config) (h : Region m v n) {size : Size} {off : Off}
    (ok : within size off n) :
    ∃ x, m.load cfg.host cfg.aligned size (v + off.signExtend 64) = .ok x := by
  obtain ⟨_, hi, aligned⟩ := of_decide_eq_true ok
  have bound := h.bound
  have pos : 0 < bytes size := by cases size <;> decide
  have addr : (v + off.signExtend 64).toNat = v.toNat + (off.signExtend 64).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have fits : ¬ (v + off.signExtend 64).toNat + bytes size > 2^64 := by omega
  have align : (v + off.signExtend 64).toNat % bytes size = 0 := by
    have := h.aligned
    cases size <;> simp only [bytes] at aligned ⊢ <;> omega
  have span : checkSpan cfg.aligned size (v + off.signExtend 64) = .ok () := by
    simp only [checkSpan, ite_eq_right fits, align, bne_self_eq_false, Bool.and_false]
    rfl
  obtain ⟨x, hx⟩ := read_some cfg.host (bytes size)
    (fun i => (m ((v + off.signExtend 64).toNat + i)).byte?) (by
      intro i lt
      rw [addr, Nat.add_assoc]
      exact h.readable _ (by omega))
  exact ⟨x, by simp only [Memory.load, span, hx]; rfl⟩

end Silmaril.Proofs.Machine.BPF.CallSafety
