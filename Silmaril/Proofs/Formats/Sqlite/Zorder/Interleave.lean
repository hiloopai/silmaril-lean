module

public import Silmaril.Formats.Sqlite.Zorder.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Zorder

open Silmaril.Formats.Sqlite.Zorder

theorem position_lt_iff {bits n : Nat} (axis : Fin n) (k : Nat) :
    position axis k < bits ↔ k < axisWidth bits axis := by
  have hn : 0 < n := Nat.zero_lt_of_lt axis.isLt
  have ha := axis.isLt
  have hr := Nat.mod_lt bits hn
  have hsplit := Nat.mod_add_div bits n
  unfold position axisWidth
  rcases Nat.lt_trichotomy k (bits / n) with h | rfl | h
  · have hmul := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    omega
  · split <;> omega
  · have hmul := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    split <;> omega

private theorem position_mod {n : Nat} (axis : Fin n) (k : Nat) :
    position axis k % n = axis.val := by
  rw [position, Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt axis.isLt]

private theorem position_div {n : Nat} (axis : Fin n) (k : Nat) (hn : 0 < n) :
    position axis k / n = k := by
  rw [position, Nat.add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt axis.isLt, Nat.add_zero]

theorem extract_digit {bits n : Nat} (z : BitVec bits) (axis : Fin n) {k : Nat}
    (inside : k < axisWidth bits axis) :
    (extract z axis).getLsbD k = z.getLsbD (position axis k) := by
  rw [extract, BitVec.getLsbD_ofFnLE, dite_eq_left inside]

theorem interleave_digit {bits n : Nat} (positive : 0 < n) (x : Coordinates bits n)
    (axis : Fin n) {k : Nat} (inside : k < axisWidth bits axis) :
    (interleave positive x).getLsbD (position axis k) = (x axis).getLsbD k := by
  have fits := (position_lt_iff axis k).mpr inside
  have owner : (⟨position axis k % n, Nat.mod_lt _ positive⟩ : Fin n) = axis :=
    Fin.ext (position_mod axis k)
  rw [interleave, BitVec.getLsbD_ofFnLE, dite_eq_left fits, position_div axis k positive]
  exact congrArg (fun a => (x a).getLsbD k) owner

theorem extract_interleave {bits n : Nat} (positive : 0 < n) (x : Coordinates bits n)
    (axis : Fin n) : extract (interleave positive x) axis = x axis := by
  apply BitVec.eq_of_getLsbD_eq
  intro k inside
  rw [extract_digit _ _ inside, interleave_digit _ _ _ inside]

theorem interleave_extract {bits n : Nat} (positive : 0 < n) (z : BitVec bits) :
    interleave positive (extract z) = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro p inside
  let axis : Fin n := ⟨p % n, Nat.mod_lt _ positive⟩
  have hpos : position axis (p / n) = p := Nat.mod_add_div p n
  have hwidth := (position_lt_iff axis (p / n)).mp (hpos ▸ inside)
  rw [← hpos, interleave_digit _ _ _ hwidth, extract_digit _ _ hwidth]

end Silmaril.Proofs.Formats.Sqlite.Zorder
