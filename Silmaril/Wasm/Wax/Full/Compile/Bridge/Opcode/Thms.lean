module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
public import Silmaril.Wasm.Binary.Core.Opcodes
import Mathlib.Tactic.CasesM

@[expose] public section

/-! # Bridge: the projection preserves opcodes

For every target instruction whose encoding is its opcode alone, the bridge is checked
against the Core 3.0 binary grammar (`Binary.Core.Opcodes`, transcribed rule by rule from
the pinned SpecTec source):

* the projection `toCore…` is defined exactly where the Wax encoder
  (`Full.Compile.Binary.Encode`) has an opcode, and
* the Core instruction it returns is the one the spec's table assigns to that opcode.

So the operator, shape, width and signedness conventions of the two syntaxes agree, as
the encoders see them. Together with `Bridge.Instr.Thms` (projection and embedding are exact inverses on the
shared domain) this pins every such instruction down to its opcode.

`OpcodeAgrees code r R` says: with an opcode `code = some n`, the projection succeeds with
`i` and `R n i` holds; without one, the projection fails.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

open Binary.Core (PlainOp PrefixFBOp PrefixFCOp PrefixFDOp)

/-- The projection is defined exactly at the encoder's opcodes, and agrees with `R`. -/
def OpcodeAgrees {κ : Type} (code : Option κ) (r : Res Wasm.Instr)
    (R : κ → Wasm.Instr → Prop) : Prop :=
  match code, r with
  | some n, .ok i => R n i
  | none, .error _ => True
  | _, _ => False

/-- Scalar unary operators and conversions: one-byte opcodes, and the `0xFC` saturating
truncations. -/
theorem unOp_opcode (op : Target.NumOp Target.IntUnOp Target.FloatUnOp) :
    OpcodeAgrees (Full.Binary.unOpCode op) (toCoreUnOp op) fun
      | .inl c, i => PlainOp c.toUInt8 i
      | .inr c, i => PrefixFCOp c i := by
  cases_type* Target.NumOp Target.IntUnOp Target.FloatUnOp Target.FloatKind Target.IntKind
    Target.Signage Target.NarrowWidth <;> first | trivial | constructor

/-- Scalar binary operators and comparisons. -/
theorem binOp_opcode (op : Target.NumOp Target.IntBinOp Target.FloatBinOp) :
    PlainOp (Full.Binary.binOpCode op).toUInt8 (toCoreBinOp op) := by
  cases_type* Target.NumOp Target.IntBinOp Target.FloatBinOp Target.Signage <;> constructor

theorem vecUnOp_opcode (op : Target.VecUnOp) :
    OpcodeAgrees (Full.Binary.vecUnOpCode op) (toCoreVecUn op) PrefixFDOp := by
  cases_type* Target.VecUnOp Target.VecShape Target.FloatKind Target.Signage Target.Half
    Target.NarrowWidth Target.SmallInt <;> constructor

theorem vecBinOp_opcode (op : Target.VecBinOp) :
    OpcodeAgrees (Full.Binary.vecBinOpCode op) (toCoreVecBin op) PrefixFDOp := by
  cases_type* Target.VecBinOp Target.VecShape Target.FloatKind Target.Signage Option
    Target.NarrowWidth Target.SmallInt <;> first | trivial | constructor

theorem vecTernOp_opcode (op : Target.VecTernOp) :
    OpcodeAgrees (Full.Binary.vecTernOpCode op) (toCoreVecTern op) PrefixFDOp := by
  cases_type* Target.VecTernOp Target.VecShape Target.FloatKind <;> first | trivial | constructor

theorem vecTest_opcode (op : Target.VecTestOp) :
    OpcodeAgrees (Full.Binary.vecTestCode op) (toCoreVecTest op) PrefixFDOp := by
  cases_type* Target.VecTestOp Target.VecShape <;> first | trivial | constructor

theorem vecShift_opcode (op : Target.VecShiftOp) :
    OpcodeAgrees (Full.Binary.vecShiftCode op) (toCoreVecShift op) PrefixFDOp := by
  cases_type* Target.VecShiftOp Target.VecShape Target.Signage <;> first | trivial | constructor

theorem vecBitmask_opcode (s : Target.VecShape) :
    OpcodeAgrees (Full.Binary.vecBitmaskCode s) (toCoreVecBitmask s) PrefixFDOp := by
  cases s <;> first | trivial | constructor

theorem vecSplat_opcode (s : Target.VecShape) :
    PrefixFDOp (Full.Binary.vecSplatCode s) (.vecSplat (toCoreShape s)) := by
  cases s <;> constructor

/-- The remaining opcode-only instructions the bridge maps. -/
theorem fixed_opcodes :
    PlainOp 0xA7 (.convert .wrap) ∧ PlainOp 0xAC (.convert (.extend .signed)) ∧
    PlainOp 0xAD (.convert (.extend .unsigned)) ∧ PlainOp 0xB6 (.convert .demote) ∧
    PlainOp 0xBB (.convert .promote) ∧ PrefixFDOp 82 (.vecTernOp .bitselect) ∧
    PrefixFBOp 0x1B .externConvertAny ∧ PrefixFBOp 0x1A .anyConvertExtern ∧
    PrefixFBOp 0x1C .refI31 ∧ PrefixFBOp 0x1D (.i31Get .signed) ∧
    PrefixFBOp 0x1E (.i31Get .unsigned) ∧ PrefixFBOp 0x0F .arrayLen := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor

end Silmaril.Wasm.Wax.Full.Bridge
