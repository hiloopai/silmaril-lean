module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms

@[expose] public section

/-! # Proofs: the post-pass on the lowered constant code -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem refs_types (b : BitVec 32) :
    Lower.fieldTypeRefs (constTypesField (constFieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem refs_func (s : String) : Lower.fieldTypeRefs (constFuncField s) = ["t_0"] := by
  with_unfolding_all rfl
private theorem instrs_types (b : BitVec 32) :
    Lower.fieldInstrs (constTypesField (constFieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem instrs_func (s : String) :
    Lower.fieldInstrs (constFuncField s) = [.const (.i32 s)] := by
  with_unfolding_all rfl
private theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.i32 s)) = [] := by
  with_unfolding_all rfl
private theorem refFuncs_const (s : String) :
    Lower.refFuncs (Target.preorderList [Target.Instr.const (.i32 s) (R := Target.Spelling.text)]) =
      [] := by
  with_unfolding_all rfl
private theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by
  with_unfolding_all rfl

theorem recSentinel_const (b : BitVec 32) (s : String) :
    recSentinel [constTypesField (constFieldCtx b).info.remap, constFuncField s] = .ok () := by
  simp [recSentinel, refs_types, refs_func, instrs_types, instrs_func, typeRefs_const]
  rfl

theorem synthesizedFields_const (b : BitVec 32) (s : String) :
    Lower.synthesizedFields (constFieldCtx b).info.remap []
      [constTypesField (constFieldCtx b).info.remap, constFuncField s] = [] := by
  simp [Lower.synthesizedFields, refs_types, refs_func, instrs_types, instrs_func, typeRefs_const,
    foldOrder_nil]
  simp [constTypesField, constFuncField, refFuncs_const, foldOrder_nil]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
