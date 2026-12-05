module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Mnemonic.Defs

public section

/-! # WAT mnemonic tables: domain

Each partial mnemonic table is defined exactly where the binary encoder has an opcode
for the same operator, so the renderer and the encoder accept the same instructions. -/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target

theorem gate_isSome {α : Type} (code : Option α) (s : String) :
    (gate code s).isSome = code.isSome := by cases code <;> rfl

theorem unOp_isSome (op : NumOp IntUnOp FloatUnOp) :
    (unOp op).isSome = (Binary.unOpCode op).isSome := gate_isSome _ _
theorem vecUnOp_isSome (op : VecUnOp) :
    (vecUnOp op).isSome = (Binary.vecUnOpCode op).isSome := gate_isSome _ _
theorem vecBinOp_isSome (op : VecBinOp) :
    (vecBinOp op).isSome = (Binary.vecBinOpCode op).isSome := gate_isSome _ _
theorem vecTest_isSome (op : VecTestOp) :
    (vecTest op).isSome = (Binary.vecTestCode op).isSome := gate_isSome _ _
theorem vecShift_isSome (op : VecShiftOp) :
    (vecShift op).isSome = (Binary.vecShiftCode op).isSome := gate_isSome _ _
theorem vecBitmask_isSome (s : VecShape) :
    (vecBitmask s).isSome = (Binary.vecBitmaskCode s).isSome := gate_isSome _ _
theorem vecTernOp_isSome (op : VecTernOp) :
    (vecTernOp op).isSome = (Binary.vecTernOpCode op).isSome := gate_isSome _ _
theorem vecExtract_isSome (s : VecShape) (sg : Option Signage) :
    (vecExtract s sg).isSome = (Binary.vecExtractCode s sg).isSome := gate_isSome _ _
theorem loadS_isSome (t : IntKind) (w : NarrowWidth) (s : Signage) :
    (loadS t w s).isSome = (Binary.loadSCode t w s).isSome := gate_isSome _ _
theorem storeS_isSome (t : IntKind) (w : NarrowWidth) :
    (storeS t w).isSome = (Binary.storeSCode t w).isSome := gate_isSome _ _
theorem atomic_isSome (op : AtomicOp) :
    (atomic op).isSome = (Atomics.opcode? op).isSome := gate_isSome _ _

end Silmaril.Wasm.Wax.Full.Wat
