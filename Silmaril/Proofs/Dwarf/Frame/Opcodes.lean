module

public import Silmaril.Dwarf.Frame.Encoding.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame.Opcodes

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Encoding
open Grammar (Pattern)
open Wire (Cursor Endian)

private theorem unsigned (k : Nat → Pattern Instr) (e : Endian) (c r : Cursor) (i : Instr) :
    (Pattern.unsigned k).Matches e c i r ↔
      ∃ n m, Unsigned c n m ∧ (k n).Matches e m i r := by
  constructor
  · rintro ⟨d, m, hd, lt, hk⟩
    exact ⟨_, m, ⟨lt, d, hd, rfl⟩, hk⟩
  · rintro ⟨_, m, ⟨lt, d, hd, rfl⟩, hk⟩
    exact ⟨d, m, hd, lt, hk⟩

private theorem signed (k : Int → Pattern Instr) (e : Endian) (c r : Cursor) (i : Instr) :
    (Pattern.signed k).Matches e c i r ↔
      ∃ n m, Signed c n m ∧ (k n).Matches e m i r := by
  constructor
  · rintro ⟨d, m, hd, lo, hi, hk⟩
    exact ⟨_, m, ⟨lo, hi, d, hd, rfl⟩, hk⟩
  · rintro ⟨_, m, ⟨lo, hi, d, hd, rfl⟩, hk⟩
    exact ⟨d, m, hd, lo, hi, hk⟩

private theorem block (k : List UInt8 → Instr) (e : Endian) (c r : Cursor) (i : Instr) :
    (Grammar.block k).Matches e c i r ↔ ∃ bs, Block c bs r ∧ i = k bs := by
  rw [Grammar.block, unsigned]
  constructor
  · rintro ⟨n, m, hn, slice, rest, part, eq, rfl⟩
    have len : slice.bytes.length = n := by
      rw [Wire.bytes_length, Wire.Cursor.remaining, part.2.1, part.2.2.1]
      omega
    exact ⟨slice.bytes, ⟨m, slice, len.symm ▸ hn, len.symm ▸ part, rfl⟩, eq⟩
  · rintro ⟨bs, ⟨m, slice, hn, hp, rfl⟩, eq⟩
    exact ⟨_, m, hn, slice, r, hp, eq, rfl⟩

private theorem fixed (width : Nat) (k : Nat → Pattern Instr) (e : Endian)
    (c r : Cursor) (i : Instr) :
    (Pattern.fixed width k).Matches e c i r ↔
      ∃ n m, Wire.Field e width c n m ∧ (k n).Matches e m i r := Iff.rfl

private theorem result (j : Instr) (e : Endian) (c r : Cursor) (i : Instr) :
    (Pattern.result j).Matches e c i r ↔ r = c ∧ i = j := and_comm

theorem form_table (form : Form) (w : Width) (f : Int) :
    ∃ p, Grammar.opcode w f form.number = some p ∧
      ∀ e c i r, p.Matches e c i r ↔ form.Operands e w f c i r := by
  cases form <;> simp (disch := omega) [Form.number, Grammar.opcode, Form.Operands,
    ite_eq_right]
  all_goals simp [unsigned, signed, block, fixed, result, Int.mul_comm, ← and_assoc]
  all_goals intros; exact and_comm

theorem exhaustive (w : Width) (f : Int) (code : Nat) (h : Grammar.opcode w f code ≠ none) :
    ∃ form : Form, form.number = code := by
  have bound : ¬ 256 ≤ code := by
    intro bad
    exact h (by simp [Grammar.opcode, bad])
  by_cases restore : 192 ≤ code
  · exact ⟨.restore ⟨code - 192, by omega⟩, by simp [Form.number]; omega⟩
  by_cases offset : 128 ≤ code
  · exact ⟨.offset ⟨code - 128, by omega⟩, by simp [Form.number]; omega⟩
  by_cases advance : 64 ≤ code
  · exact ⟨.advanceLoc ⟨code - 64, by omega⟩, by simp [Form.number]; omega⟩
  simp only [Grammar.opcode, bound, restore, offset, advance,
    ↓reduceIte] at h
  split at h
  · exact ⟨.nop, rfl⟩
  · exact ⟨.setLoc, rfl⟩
  · exact ⟨.advanceLoc1, rfl⟩
  · exact ⟨.advanceLoc2, rfl⟩
  · exact ⟨.advanceLoc4, rfl⟩
  · exact ⟨.offsetExtended, rfl⟩
  · exact ⟨.restoreExtended, rfl⟩
  · exact ⟨.undefined, rfl⟩
  · exact ⟨.sameValue, rfl⟩
  · exact ⟨.register, rfl⟩
  · exact ⟨.rememberState, rfl⟩
  · exact ⟨.restoreState, rfl⟩
  · exact ⟨.defCfa, rfl⟩
  · exact ⟨.defCfaRegister, rfl⟩
  · exact ⟨.defCfaOffset, rfl⟩
  · exact ⟨.defCfaExpression, rfl⟩
  · exact ⟨.expression, rfl⟩
  · exact ⟨.offsetExtendedSf, rfl⟩
  · exact ⟨.defCfaSf, rfl⟩
  · exact ⟨.defCfaOffsetSf, rfl⟩
  · exact ⟨.valOffset, rfl⟩
  · exact ⟨.valOffsetSf, rfl⟩
  · exact ⟨.valExpression, rfl⟩
  · contradiction

theorem instruction_iff (e : Endian) (w : Width) (f : Int) (c : Cursor) (i : Instr) (r : Cursor) :
    Grammar.Encodes e w f c i r ↔ Instruction e w f c i r := by
  constructor
  · rintro ⟨code, mid, p, field, hp, args⟩
    obtain ⟨form, rfl⟩ := exhaustive w f code (by rw [hp]; simp)
    obtain ⟨_, hp', eq⟩ := form_table form w f
    cases Option.some.inj (hp.symm.trans hp')
    exact ⟨form, mid, field, (eq ..).mp args⟩
  · rintro ⟨form, mid, field, args⟩
    obtain ⟨p, hp, eq⟩ := form_table form w f
    exact ⟨_, mid, p, field, hp, (eq ..).mpr args⟩

theorem program_iff (e : Endian) (w : Width) (f : Int) (c : Cursor) (ops : List Instr) :
    Decode.ProgramBytes e w f c ops ↔ Program e w f c ops := by
  constructor
  · intro h
    induction h with
    | done h => exact .done h
    | next enc ok _ ih => exact .next ((instruction_iff ..).mp enc) ok ih
  · intro h
    induction h with
    | done h => exact .done h
    | next enc ok _ ih => exact .next ((instruction_iff ..).mpr enc) ok ih

end Silmaril.Proofs.Dwarf.Frame.Opcodes
