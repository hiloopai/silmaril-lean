module

public import Silmaril.Dwarf.Location.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf.Location

private theorem bind_ok {α β : Type} {x : Except Fault α} {f : α → Except Fault β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem load_spec (m : Machine) (addr n x : Nat) (h : m.load addr n = .ok x) :
    x < 256 ^ n ∧ ∀ i < n, addr + i < m.size.modulus ∧
      ∃ b, m.mem (addr + i) = some b ∧ (x / 256 ^ i) % 256 = b.toNat := by
  induction n generalizing addr x with
  | zero => simp [Machine.load] at h; simp [← h]
  | succ n ih =>
    simp only [Machine.load, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨a, ha, b, hb, y, hy, rfl⟩ := h
    unfold Machine.address at ha
    split at ha
    next ok =>
      cases Except.ok.inj ha
      have hm : m.mem addr = some b := by
        cases h : m.mem addr <;> simp [require, h] at hb ⊢
        exact hb
      obtain ⟨bound, bytes⟩ := ih _ _ hy
      have small := b.toNat_lt
      constructor
      · rw [Nat.pow_succ]; omega
      · intro i hi
        cases i with
        | zero =>
          refine ⟨ok, b, hm, ?_⟩
          simp [Nat.mod_eq_of_lt small]
        | succ i =>
          have hd : (b.toNat + 256 * y) / 256 = y := by omega
          rw [Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, hd]
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using bytes i (by omega)
    next => cases ha

private theorem wrap_lt (s : Size) (n : Int) : s.wrap n < s.modulus := by
  have hp : 0 < s.modulus := Nat.pow_pos (by decide)
  have h := Int.emod_lt_of_pos n (show 0 < (s.modulus : Int) by omega)
  unfold Size.wrap
  omega

private theorem mod_lt (s : Size) (x : Nat) : x % s.modulus < s.modulus :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem address_lt (m : Machine) (a x : Nat) (h : m.address a = .ok x) :
    x < m.size.modulus := by
  unfold Machine.address at h
  split at h <;> grind

private theorem load_lt (m : Machine) (a n x : Nat) (s : Size)
    (hn : n ≤ s.bytes) (h : m.load a n = .ok x) : x < s.modulus := by
  have same : s.modulus = 256 ^ s.bytes := by cases s <;> decide
  rw [same]
  exact Nat.lt_of_lt_of_le (load_spec m a n x h).1 (Nat.pow_le_pow_right (by decide) hn)

theorem eval_lt (m : Machine) (fb : Option Nat) {ty : Ty} (e : Expr ty) (x : Nat)
    (h : e.eval m fb = .ok x) : x < (ty.size m.size).modulus := by
  induction e <;> simp only [Expr.eval, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  case literal n => subst x; exact wrap_lt _ _
  case address a => exact address_lt _ _ _ h
  case based => obtain ⟨_, _, rfl⟩ := h; exact wrap_lt _ _
  case frame => obtain ⟨_, _, _, _, rfl⟩ := h; exact wrap_lt _ _
  case cfa => obtain ⟨_, _, ha⟩ := h; exact address_lt _ _ _ ha
  case entry => obtain ⟨_, _, rfl⟩ := h; exact mod_lt _ _
  case binary =>
    obtain ⟨_, _, _, _, hop⟩ := h
    unfold Binary.apply at hop
    dsimp only at hop
    split at hop
    · cases hop
    · cases Except.ok.inj hop; exact mod_lt _ _
  case load =>
    split at h
    · cases h
    · simp only [bind_ok] at h
      obtain ⟨_, _, ha⟩ := h
      exact load_lt _ _ _ _ m.size (by grind) ha
  case constant => split at h <;> simp [Ty.size] <;> grind
  case register =>
    split at h
    · cases h
    · simp only [bind_ok, Except.ok.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact mod_lt _ _
  case typedLoad => obtain ⟨_, _, ha⟩ := h; exact load_lt _ _ _ _ _ (Nat.le_refl _) ha
  case convert => obtain ⟨_, _, rfl⟩ := h; exact wrap_lt _ _
  case reinterpret => split at h <;> grind

end Silmaril.Proofs.Dwarf.Location
