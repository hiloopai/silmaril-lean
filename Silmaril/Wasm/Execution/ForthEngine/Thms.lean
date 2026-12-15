module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Layout

/-! # Memory32 layout and word encodings for the resident Forth engine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine

theorem Loc.address_injective : Function.Injective Loc.address := Proofs.address_injective

theorem Loc.aligned (q : Loc) : q.address % 4 = 0 := Proofs.aligned q

/-- Distinct locations occupy disjoint four-byte intervals, even across lanes. -/
theorem Loc.disjoint {a b : Loc} (hne : a ≠ b) :
    a.address + 4 ≤ b.address ∨ b.address + 4 ≤ a.address :=
  Proofs.disjoint hne

theorem Loc.hdr_fits (h : Header) {pages : Nat} (hp : 1 ≤ pages) :
    (Loc.hdr h).fits pages := by
  cases h <;> simp only [Loc.fits, Loc.address, Header.offset] <;> omega

/-- All four lanes fit at the same indices. Record zero is reserved for the header. -/
theorem Loc.slot_fits_iff (l : Lane) (i : Cell) (pages : Nat) :
    (Loc.slot l i).fits pages ↔ i.toNat + 1 < pages * 4096 := by
  cases l <;> simp only [Loc.fits, Loc.address, Lane.offset] <;> omega

theorem Loc.slot_fits_max_iff (l : Lane) (i : Cell) :
    (Loc.slot l i).fits 65536 ↔ i < maxSlots := by
  rw [Loc.slot_fits_iff, BitVec.lt_def]
  change i.toNat + 1 < 268435456 ↔ i.toNat < 268435455
  omega

/-- Lowering a checked byte address to i32 preserves its unsigned value. -/
theorem Loc.address_toNat {q : Loc} {pages : Nat} (hp : pages ≤ 65536) (hf : q.fits pages) :
    (BitVec.ofNat 32 q.address).toNat = q.address := by
  unfold Loc.fits at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem Image.put_self (im : Image) (loc : Loc) (v : Cell) :
    im.put loc v loc = v := by simp [Image.put]

@[simp] theorem Image.put_other (im : Image) {loc q : Loc} (v : Cell) (h : q ≠ loc) :
    im.put loc v q = im q := by simp [Image.put, h]

@[simp] theorem Op.decode_tag (o : Op) : Op.decode o.tag = some o := by
  cases o <;> decide

theorem Op.tag_injective : Function.Injective Op.tag := by
  intro x y h
  simpa using congrArg Op.decode h

theorem Op.decode_eq_some_iff (c : Cell) (o : Op) : Op.decode c = some o ↔ o.tag = c := by
  refine ⟨fun h => ?_, fun h => h ▸ Op.decode_tag o⟩
  have eq := List.find?_some h
  exact beq_iff_eq.mp eq

theorem Status.code_injective : Function.Injective Status.code := by
  intro x y
  cases x <;> cases y <;> decide

/-! The last four bytes of a page are usable. The next slot and the first
unassigned opcode are refused. -/

example : (Loc.slot .ret 4094).fits 1 := by unfold Loc.fits; decide
example : ¬ (Loc.slot .op 4095).fits 1 := by unfold Loc.fits; decide
example : Op.decode 22 = none := by decide

end Silmaril.Wasm.Execution.ForthEngine
