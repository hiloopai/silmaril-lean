module

public import Silmaril.Dwarf.Frame.Encoding.Defs
public import Silmaril.Dwarf.Frame.Decoder.Thms
import Silmaril.Proofs.Dwarf.Frame.Opcodes
import Silmaril.Proofs.Dwarf.Frame.Header

/-! # Correspondence to the independent DWARF call-frame encodings -/

public section
namespace Silmaril.Dwarf.Frame.Encoding

/-- Includes both the in-record version-4 sizes and the externally supplied
legacy widths. Expressed entirely in terms of byte fields. -/
theorem header_iff (e : Wire.Endian) (legacy : Option Width) (item : Decode.Entry)
    (w : Width) (code : Nat) (data : Int) (ret : Nat) (rest : Wire.Cursor) :
    Decode.commonHeader e legacy item = .ok ((w, code, data, ret), rest) ↔
      Header e legacy item w code data ret rest :=
  Silmaril.Proofs.Dwarf.Frame.Header.header_iff e legacy item w code data ret rest

/-- The table implements each named form, including operand order and scaling. -/
theorem Form.table (form : Form) (w : Width) (factor : Int) :
    ∃ p, Grammar.opcode w factor form.number = some p ∧
      ∀ e c i r, p.Matches e c i r ↔ form.Operands e w factor c i r :=
  Silmaril.Proofs.Dwarf.Frame.Opcodes.form_table form w factor

/-- No additional table entries, including reserved or ABI-specific codes. -/
theorem table_exhaustive (w : Width) (factor : Int) (code : Nat)
    (h : Grammar.opcode w factor code ≠ none) : ∃ form : Form, form.number = code :=
  Silmaril.Proofs.Dwarf.Frame.Opcodes.exhaustive w factor code h

theorem instruction_iff (e : Wire.Endian) (w : Width) (f : Int)
    (c : Wire.Cursor) (i : Instr) (r : Wire.Cursor) :
    Decode.instruction e w f c = .ok (i, r) ↔
      Instruction e w f c i r ∧ Expression.Allowed e w i := by
  rw [Decode.instruction_iff, Silmaril.Proofs.Dwarf.Frame.Opcodes.instruction_iff]

theorem program_iff (e : Wire.Endian) (w : Width) (f : Int)
    (c : Wire.Cursor) (ops : List Instr) :
    Decode.stream (Decode.instruction e w f) c = .ok ops ↔ Program e w f c ops := by
  rw [Decode.program_iff, Silmaril.Proofs.Dwarf.Frame.Opcodes.program_iff]

end Silmaril.Dwarf.Frame.Encoding
