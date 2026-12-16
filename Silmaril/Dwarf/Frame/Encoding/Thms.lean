module

public import Silmaril.Dwarf.Frame.Encoding.Defs
public import Silmaril.Dwarf.Frame.Decoder.Thms
import Silmaril.Proofs.Dwarf.Frame.Opcodes
import Silmaril.Proofs.Dwarf.Frame.Header
import Silmaril.Proofs.Dwarf.Frame.Encoding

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

/-- All standard encodings before the optional expression contents are inspected. -/
theorem rawInstruction_iff (e : Wire.Endian) (w : Width) (f : Int)
    (c : Wire.Cursor) (i : Instr) (r : Wire.Cursor) :
    Decode.rawInstruction e w f c = .ok (i, r) ↔ Instruction e w f c i r := by
  rw [Decode.rawInstruction_iff, Silmaril.Proofs.Dwarf.Frame.Opcodes.instruction_iff]

theorem instruction_iff (e : Wire.Endian) (w : Width) (f : Int)
    (c : Wire.Cursor) (i : Instr) (r : Wire.Cursor) :
    Decode.instruction e w f c = .ok (i, r) ↔
      Instruction e w f c i r ∧ Expression.Allowed e w i := by
  rw [Decode.instruction_iff, Silmaril.Proofs.Dwarf.Frame.Opcodes.instruction_iff]

theorem program_iff (e : Wire.Endian) (w : Width) (f : Int)
    (c : Wire.Cursor) (ops : List Instr) :
    Decode.stream (Decode.instruction e w f) c = .ok ops ↔ Program e w f c ops := by
  rw [Decode.program_iff, Silmaril.Proofs.Dwarf.Frame.Opcodes.program_iff]

/-- Initial-rule execution is an additional condition on a well-encoded CIE. -/
theorem common_iff (e : Wire.Endian) (legacy : Option Width) (item : Decode.Entry) (cie : Cie) :
    Decode.common e legacy item = .ok cie ↔
      CommonBody e legacy item cie ∧ ∃ rules, cie.initialize = .ok rules := by
  rw [Decode.common_iff, Silmaril.Proofs.Dwarf.Frame.common_encoding]

theorem fields_iff (e : Wire.Endian) (item : Decode.Entry) (f : Fde) :
    Decode.fields e item f.cie = .ok (f.start, f.size, f.program) ↔ FrameBody e item f := by
  rw [Decode.fields_iff, Silmaril.Proofs.Dwarf.Frame.frame_encoding]

/-- All returned programs have byte witnesses. Each FDE and its resolved CIE
come from the same scanned section. -/
theorem origins (e : Wire.Endian) (legacy : Option Width) (bs : ByteArray)
    (s : DebugFrame) (h : decodeFrame e bs legacy = .ok s) : Origins e legacy bs s :=
  Silmaril.Proofs.Dwarf.Frame.origins e legacy bs s h

end Silmaril.Dwarf.Frame.Encoding
