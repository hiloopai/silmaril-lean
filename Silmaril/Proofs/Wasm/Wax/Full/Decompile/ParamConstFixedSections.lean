module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstFixedSections

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_fixed_sections (b : BitVec 32) :
    encVec encRecType (constI32 b).types =
        .ok [1, 0x60, 0, 1, 0x7F] ∧
      encSection 1 1 [1, 0x60, 0, 1, 0x7F] =
        .ok [1, 5, 1, 0x60, 0, 1, 0x7F] ∧
      encVec (fun f : Func => pure (encIdx f.type)) (constI32 b).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) ∧
      encVec encExport (constI32 b).exports =
        .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) ∧
      encSection 7 1 (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
        .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
          (encU 1 ++ [3, 114, 117, 110, 0, 0])) := by
  have hr : "run".toUTF8.data.toList = [114, 117, 110] := by
    with_unfolding_all decide
  have h1 : encU32 1 = .ok (encU 1) := by
    unfold encU32
    rfl
  have h3 : encU32 3 = .ok (encU 3) := by
    unfold encU32
    rfl
  constructor
  · simp [constI32, encVec, encList, encRecType, encSubType, encCompType,
      encFuncType, encValType, encIntType, encU32, encU]
    rfl
  constructor
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · have hlen : [1, 0x60, 0, 1, 0x7F].length = 5 := by decide
      simp only [Except.bind, Except.pure, bind, pure]
      change Except.ok ([1] ++ encU 5 ++ [1, 0x60, 0, 1, 0x7F]) =
        Except.ok [1, 5, 1, 0x60, 0, 1, 0x7F]
      have hu5 : encU 5 = [5] := by decide +kernel
      rw [hu5]
      rw [show ([1] : List UInt8) ++ [5] = [1, 5] by rfl]
      simp only [List.cons_append, List.nil_append]
    · rename_i h
      exfalso
      apply h
      decide
  constructor
  · simp only [constI32, encVec, encList, encIdx, List.length_cons,
      List.length_nil, Except.bind, Except.pure, bind, pure, h1]
    simp [Idx.toNat]
  constructor
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exfalso
      apply h
      simp [encU]
  constructor
  · simp only [constI32, encVec, encList, encExport, encName, encIdx,
      List.length_cons, List.length_nil, Except.bind, Except.pure, bind, pure]
    rw [hr, h1]
    have hrun : ([114, 117, 110] : List UInt8).length = 3 := by decide
    rw [hrun, h3]
    simp only [Except.ok.injEq]
    rw [encU.eq_1]
    simp [encU, Idx.toNat]
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exfalso
      apply h
      simp [encU]

theorem constI32_empty_encoder_inputs (b : BitVec 32) :
    encVec encImport (constI32 b).imports = .ok [0] ∧
      encVec encMemory (constI32 b).memories = .ok [0] ∧
      encVec (fun t : TagType => pure (encTagType t)) (constI32 b).tags = .ok [0] ∧
      encVec encGlobal (constI32 b).globals = .ok [0] ∧
      encVec (encTableWith encExpr) (constI32 b).tables = .ok [0] ∧
      encVec encElem (constI32 b).elems = .ok [0] ∧
      encVec encData (constI32 b).data = .ok [0] ∧
      encU32 (constI32 b).data.length = .ok [0] := by
  simp [constI32, encVec, encList, encU32, encU]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstFixedSections
