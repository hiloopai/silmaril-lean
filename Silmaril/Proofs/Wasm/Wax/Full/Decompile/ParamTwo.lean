module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNum
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem decompile_twoConstI32 (b₁ b₂ : BitVec 32) :
    Convert.decompile (twoConstI32 b₁ b₂) =
      .ok (twoConstAst (Convert.intLit .i32 b₁) (Convert.intLit .i32 b₂)) := by
  with_unfolding_all rfl

theorem funcName_one : Convert.funcName 1 = "f_1" := by
  simp only [Convert.funcName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem a_bytes : "a".toByteArray.toList = [97] := by
  have h : "a" = String.ofList ['a'] := by simp
  rw [h, String.toByteArray_ofList, List.utf8Encode_eq_toByteArray]
  simp [String.utf8EncodeChar]
  with_unfolding_all decide

theorem stringLit_a : Render.stringLit "a".toByteArray.toList = "\"a\"" := by
  rw [a_bytes]
  simp [Render.stringLit]

theorem b_bytes : "b".toByteArray.toList = [98] := by
  have h : "b" = String.ofList ['b'] := by simp
  rw [h, String.toByteArray_ofList, List.utf8Encode_eq_toByteArray]
  simp [String.utf8EncodeChar]
  with_unfolding_all decide

theorem stringLit_b : Render.stringLit "b".toByteArray.toList = "\"b\"" := by
  rw [b_bytes]
  simp [Render.stringLit]

set_option linter.unusedSimpArgs false in
theorem render_two (n₁ n₂ : Bool) (s₁ s₂ : String) (h₁ : NoSignPrefix s₁) (h₂ : NoSignPrefix s₂) :
    Render.render (twoConstAst (signed n₁ (.int s₁)) (signed n₂ (.int s₂))) =
      .ok (twoConstText (signedText n₁ s₁) (signedText n₂ s₂)) := by
  have ha := stringLit_a
  have hb := stringLit_b
  obtain ⟨h1, h2, h3⟩ := h₁
  obtain ⟨h4, h5, h6⟩ := h₂
  cases n₁ <;> cases n₂ <;>
  · refine (show Render.render _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [typeName_zero, funcName_zero, funcName_one, ha, hb, Convert.stringAttr, Convert.ident,
      Located.noLoc, Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced, Instr.ofDesc,
      Render.startsWithBlock, String.append_assoc, toString, twoConstText, signedText, signed,
      Render.isBlockLike, constFnField]
    rw [← String.toList_inj]
    simp [h1, h2, h3, h4, h5, h6, Render.paren, Render.unOp, Render.pUnary, Render.pStmt]

theorem intLit_i32_signed (b : BitVec 32) :
    Convert.intLit .i32 b = signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs)) := by
  have e : Convert.intLit .i32 b =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := rfl
  rw [e]
  by_cases h : b.toInt < 0
  · have e2 : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp [h, e2, signed]
  · have e2 : b.toInt.natAbs = b.toInt.toNat := by omega
    simp [h, e2, signed]

theorem render_twoConstI32 (b₁ b₂ : BitVec 32) :
    Render.render (twoConstAst (Convert.intLit .i32 b₁) (Convert.intLit .i32 b₂)) =
      .ok (twoConstText (Literal.intSpelling b₁) (Literal.intSpelling b₂)) := by
  rw [intLit_i32_signed, intLit_i32_signed,
    render_two _ _ _ _ (noSignPrefix_repr _) (noSignPrefix_repr _),
    signedText_intSpelling, signedText_intSpelling]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
