module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Defs

public section

/-! # Opcode tables of the Wax target decoder: completeness and inversion

Each operator list of `Decode.Ops.Defs` contains every operator, and looking up an
operator's code with `ofCode` gives back that operator. The first fact is proved by
case analysis, the second by evaluating the finite tables in the kernel. -/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Target

/-- What `ofCode` finds has the code it was looked up by. -/
theorem code_of_ofCode {α : Type} {all : List α} {code : α → Option Nat} {c : Nat} {x : α}
    (h : ofCode all code c = some x) : code x = some c := by
  simpa using List.find?_some h

/-- An operator list is *complete* if it lists every operator. -/
def Complete (α : Type) (all : List α) : Prop := ∀ x : α, x ∈ all

/-- The lookup `ofCode all code` inverts `code` on `all`. -/
def Inverts {α : Type} [DecidableEq α] (all : List α) (code : α → Option Nat) : Bool :=
  all.all fun x => match code x with
    | some c => ofCode all code c == some x
    | none => true

theorem ofCode_of_inverts {α : Type} [DecidableEq α] {all : List α}
    {code : α → Option Nat} (h : Inverts all code = true) {x : α} (hx : x ∈ all) {c : Nat}
    (hc : code x = some c) : ofCode all code c = some x := by
  have := (List.all_eq_true.mp h) x hx
  simpa [hc] using this

/-- Case analysis down to the enumeration constructors, then membership by evaluation. -/
local macro "enum_complete" : tactic =>
  `(tactic| (intro x; cases x <;> (repeat' (first | (rename_i h; cases h))) <;> decide))

theorem IntUnOp.complete : Complete _ IntUnOp.all := by enum_complete
theorem FloatUnOp.complete : Complete _ FloatUnOp.all := by enum_complete
theorem IntBinOp.complete : Complete _ IntBinOp.all := by enum_complete
theorem FloatBinOp.complete : Complete _ FloatBinOp.all := by enum_complete
theorem unOps_complete : Complete _ unOps := by enum_complete
theorem binOps_complete : Complete _ binOps := by enum_complete
theorem VecUnOp.complete : Complete _ VecUnOp.all := by enum_complete
theorem VecBinOp.complete : Complete _ VecBinOp.all := by enum_complete
theorem VecTernOp.complete : Complete _ VecTernOp.all := by enum_complete
theorem VecTestOp.complete : Complete _ VecTestOp.all := by enum_complete
theorem VecShiftOp.complete : Complete _ VecShiftOp.all := by enum_complete
theorem VecLoadOp.complete : Complete _ VecLoadOp.all := by enum_complete
theorem NumType.complete : Complete _ NumType.all := by enum_complete
theorem LaneWidth.complete : Complete _ LaneWidth.all := by enum_complete
theorem shapes_complete : Complete _ shapes := by enum_complete

theorem unOpByte_inverts : Inverts unOps unOpByte = true := by decide +kernel
theorem unOpFC_inverts : Inverts unOps unOpFC = true := by decide +kernel
theorem binOps_inverts : Inverts binOps (some ∘ binOpCode) = true := by decide +kernel
theorem vecUnOp_inverts : Inverts VecUnOp.all vecUnOpCode = true := by decide +kernel
theorem vecBinOp_inverts : Inverts VecBinOp.all vecBinOpCode = true := by decide +kernel
theorem vecTernOp_inverts : Inverts VecTernOp.all vecTernOpCode = true := by decide +kernel
theorem vecTest_inverts : Inverts VecTestOp.all vecTestCode = true := by decide +kernel
theorem vecShift_inverts : Inverts VecShiftOp.all vecShiftCode = true := by decide +kernel
theorem vecBitmask_inverts : Inverts shapes vecBitmaskCode = true := by decide +kernel
theorem vecLoad_inverts : Inverts VecLoadOp.all vecLoadCode? = true := by decide +kernel
theorem vecSplat_inverts : Inverts shapes (some ∘ vecSplatCode) = true := by decide +kernel
theorem vecReplace_inverts : Inverts shapes (some ∘ vecReplaceCode) = true := by
  decide +kernel
theorem vecExtract_inverts :
    Inverts extractOps (fun p => vecExtractCode p.1 p.2) = true := by decide +kernel
theorem loadS_inverts :
    Inverts loadSOps (fun p => loadSCode p.1 p.2.1 p.2.2) = true := by decide +kernel
theorem storeS_inverts : Inverts storeSOps (fun p => storeSCode p.1 p.2) = true := by
  decide +kernel
theorem load_inverts : Inverts NumType.all (some ∘ loadCode) = true := by decide +kernel
theorem store_inverts : Inverts NumType.all (some ∘ storeCode) = true := by decide +kernel

/-! ## Readback of the encoder's opcode tables

For every operator the encoder gives a code, the decoder's lookup of that code gives
the operator back. -/

theorem unOpByte_readback {op : NumOp IntUnOp FloatUnOp} {c : Nat} (h : unOpByte op = some c) :
    ofCode unOps unOpByte c = some op := ofCode_of_inverts unOpByte_inverts (unOps_complete op) h
theorem unOpFC_readback {op : NumOp IntUnOp FloatUnOp} {c : Nat} (h : unOpFC op = some c) :
    ofCode unOps unOpFC c = some op := ofCode_of_inverts unOpFC_inverts (unOps_complete op) h
theorem binOp_readback (op : NumOp IntBinOp FloatBinOp) :
    ofCode binOps (some ∘ binOpCode) (binOpCode op) = some op :=
  ofCode_of_inverts binOps_inverts (binOps_complete op) rfl
theorem vecUnOp_readback {op : VecUnOp} {c : Nat} (h : vecUnOpCode op = some c) :
    ofCode VecUnOp.all vecUnOpCode c = some op :=
  ofCode_of_inverts vecUnOp_inverts (VecUnOp.complete op) h
theorem vecBinOp_readback {op : VecBinOp} {c : Nat} (h : vecBinOpCode op = some c) :
    ofCode VecBinOp.all vecBinOpCode c = some op :=
  ofCode_of_inverts vecBinOp_inverts (VecBinOp.complete op) h
theorem vecTernOp_readback {op : VecTernOp} {c : Nat} (h : vecTernOpCode op = some c) :
    ofCode VecTernOp.all vecTernOpCode c = some op :=
  ofCode_of_inverts vecTernOp_inverts (VecTernOp.complete op) h
theorem vecTest_readback {op : VecTestOp} {c : Nat} (h : vecTestCode op = some c) :
    ofCode VecTestOp.all vecTestCode c = some op :=
  ofCode_of_inverts vecTest_inverts (VecTestOp.complete op) h
theorem vecShift_readback {op : VecShiftOp} {c : Nat} (h : vecShiftCode op = some c) :
    ofCode VecShiftOp.all vecShiftCode c = some op :=
  ofCode_of_inverts vecShift_inverts (VecShiftOp.complete op) h
theorem vecLoad_readback (op : VecLoadOp) :
    ofCode VecLoadOp.all vecLoadCode? (vecLoadCode op) = some op :=
  ofCode_of_inverts vecLoad_inverts (VecLoadOp.complete op) rfl

end Silmaril.Wasm.Wax.Full.Binary.Decode
