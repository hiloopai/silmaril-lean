module

public import Silmaril.Machine.X86.SailAdd8.Defs
import Silmaril.Proofs.Machine.X86.SailAdd8.Correctness
import Silmaril.X86.Ext8.Lemmas

/-!
# Comparison of the handwritten `ADD CL, AL` fragments

The first group compares helper outputs. The machine theorems concern
Silmaril's Ext8 decoder and executor only. See [the scope and source map](README.md).
-/

public section

namespace Silmaril.Machine.X86.SailAdd8

open Silmaril.X86

/-- Equality includes the result byte and all six arithmetic flags. -/
theorem shina_eq_rems (cl al : Byte) : shina cl al = rems cl al :=
  Proofs.Machine.X86.SailAdd8.shina_eq_rems cl al

theorem result_byte (cl al : Byte) (af : Bool) :
    (shina cl al).value = cl + al ∧ (rems cl al).value = cl + al ∧
      (tiny cl al af).value = cl + al := ⟨rfl, rfl, rfl⟩

/-- PF, ZF, SF and OF agree unconditionally. CF and AF are specified individually. -/
theorem tiny_flags (cl al : Byte) (af : Bool) :
    (tiny cl al af).flags =
      { (shina cl al).flags with carry := (shina cl al).flags.adjust, adjust := af } :=
  Proofs.Machine.X86.SailAdd8.tiny_flags cl al af

theorem tiny_eq_shina_iff (cl al : Byte) (af : Bool) :
    tiny cl al af = shina cl al ↔ AgreementDomain cl al af :=
  Proofs.Machine.X86.SailAdd8.tiny_eq_shina_iff cl al af

theorem tiny_eq_rems_iff (cl al : Byte) (af : Bool) :
    tiny cl al af = rems cl al ↔ AgreementDomain cl al af := by
  rw [← shina_eq_rems, tiny_eq_shina_iff]

/-- The input at the OpenSSL example boundary. Both CF and AF differ. -/
theorem counterexample :
    let a := shina 0x0f 1
    let b := tiny 0x0f 1 false
    a.value = 0x10 ∧ b.value = 0x10 ∧
    (a.flags.carry, a.flags.adjust) = (false, true) ∧
    (b.flags.carry, b.flags.adjust) = (true, false) ∧ b ≠ a := by decide

-- Full carry without nibble carry, then both carries with either incoming AF.
example : ¬AgreementDomain 0xf0 0x10 false := by decide
example : AgreementDomain 0xff 1 true ∧ ¬AgreementDomain 0xff 1 false := by decide

/-! ## Register writeback and Silmaril Ext8 -/

theorem Observation.write_low (o : Observation) (s : State) :
    ((o.write s).read .rcx).setWidth 8 = o.value :=
  Ext.writeByte_read_low s .rcx o.value

theorem Observation.write_high (o : Observation) (s : State) :
    (o.write s).read .rcx >>> 8 = s.read .rcx >>> 8 :=
  Ext.writeByte_read_high s .rcx o.value

theorem Observation.write_other (o : Observation) (s : State) (q : Reg) (h : q ≠ .rcx) :
    (o.write s).read q = s.read q :=
  Ext.writeByte_read_other s .rcx q o.value h

theorem shina_flags_eq_addFlagsN (cl al : Byte) :
    (shina cl al).flags.toFlags = Ext.addFlagsN cl al :=
  Proofs.Machine.X86.SailAdd8.shina_flags_eq_addFlagsN cl al

/-- Decode exactly the given two bytes, including operand direction and length. -/
theorem decode_ext8 : Ext8.decode [0x00, 0xc1] = some (.new form, 2) := by decide

example : Ext8.decode [0x00] = none := by decide
example : Ext8.decode [0x00, 0xc8] ≠ some (.new form, 2) := by decide

/-- Execution after decoding, with no fetch or permission check. -/
theorem exec_ext8 (s : State) (memory : Silmaril.Process.Memory) :
    Ext8.exec (.new form) s memory 2 =
      .ok { (shina ((s.read .rcx).setWidth 8) ((s.read .rax).setWidth 8)).write s with
        rip := s.rip + 2 } memory := by
  simp only [Ext8.exec, form, Observation.write, shina_flags_eq_addFlagsN]
  rw [Ext8.execNew_alu_reg (by decide)]
  rfl

end Silmaril.Machine.X86.SailAdd8
