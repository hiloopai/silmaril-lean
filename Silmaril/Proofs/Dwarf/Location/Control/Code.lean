module

public import Silmaril.Dwarf.Location.Control.Code.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location.Control

open Silmaril.Dwarf.Location.Control

private theorem tiles_le {a b : Nat} {is : List Instruction} (h : Tiles a b is) : a ≤ b := by
  induction is generalizing a with
  | nil => exact Nat.le_of_eq h
  | cons j js ih => exact Nat.le_trans (Nat.le_of_lt h.2.1) (ih h.2.2)

theorem bounds {a b : Nat} {is : List Instruction} (h : Tiles a b is)
    {i : Instruction} (mem : i ∈ is) : a ≤ i.pos ∧ i.pos < i.next ∧ i.next ≤ b := by
  induction is generalizing a with
  | nil => simp at mem
  | cons j js ih =>
    rcases h with ⟨start, adv, rest⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨by omega, by omega, tiles_le rest⟩
    · have := ih rest tail
      omega

private theorem find_pos {a b : Nat} {is : List Instruction} (h : Tiles a b is)
    {i : Instruction} (mem : i ∈ is) :
    is.find? (fun j => j.pos == i.pos) = some i := by
  induction is generalizing a with
  | nil => simp at mem
  | cons j js ih =>
    rcases h with ⟨start, adv, rest⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have diff : j.pos ≠ i.pos := by have := bounds rest tail; omega
      simpa [diff] using ih rest tail

theorem fetch_iff (p : Checked) (ip : Nat) (i : Instruction) :
    p.val.fetch ip = some i ↔ i ∈ p.val.code ∧ i.pos = ip := by
  constructor
  · intro h
    unfold Program.fetch at h
    have pos := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp pos⟩
  · rintro ⟨mem, rfl⟩
    exact find_pos p.property.2.2.1 mem

/-- Resolve the signed sum without wrapping or saturation. -/
theorem target_spec (p : Checked) (i : Instruction) (d : Int)
    (mem : i ∈ p.val.code) (branch : i.op.displacement = some d) :
    let target := (i.next : Int) + d
    0 ≤ target ∧ (target = p.val.stop ∨ ∃ j, p.val.fetch target.toNat = some j) := by
  have legal := (p.property.2.2.2 i mem).2 d (by simp [branch])
  rcases legal.2.2.2 with endPos | ⟨j, jm, pos⟩
  · exact ⟨by omega, Or.inl endPos⟩
  · exact ⟨by omega, Or.inr ⟨j, (fetch_iff ..).mpr ⟨jm, by omega⟩⟩⟩

private theorem outside {a b : Nat} {is : List Instruction} (h : Tiles a b is)
    {i j : Instruction} (hi : i ∈ is) (hj : j ∈ is) : j.pos ≤ i.pos ∨ i.next ≤ j.pos := by
  induction is generalizing a with
  | nil => simp at hi
  | cons k ks ih =>
    rcases h with ⟨start, adv, rest⟩
    rcases List.mem_cons.mp hi with rfl | tailI
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact .inl (Nat.le_refl _)
      · exact .inr (bounds rest hj).1
    · rcases List.mem_cons.mp hj with rfl | hj
      · have := bounds rest tailI
        omega
      · exact ih rest tailI hj

theorem no_operand_target (p : Checked) (i j : Instruction) (d : Int)
    (hi : i ∈ p.val.code) (hj : j ∈ p.val.code) (branch : i.op.displacement = some d) :
    (i.next : Int) + d ≤ j.pos ∨ (j.next : Int) ≤ (i.next : Int) + d := by
  obtain ⟨pos, endPos | ⟨k, hk⟩⟩ := target_spec p i d hi branch
  · have := bounds p.property.2.2.1 hj
    omega
  · obtain ⟨mem, eq⟩ := (fetch_iff ..).mp hk
    have := outside p.property.2.2.1 hj mem
    omega

end Silmaril.Proofs.Dwarf.Location.Control
