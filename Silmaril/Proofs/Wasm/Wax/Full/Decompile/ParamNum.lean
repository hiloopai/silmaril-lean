module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Literal text with no leading `-`, `+` or `!`. -/
def NoSignPrefix (s : String) : Prop :=
  ¬ ['-'] <+: s.toList ∧ ¬ ['+'] <+: s.toList ∧ ¬ ['!'] <+: s.toList

set_option linter.unusedSimpArgs false in
theorem render_i64 (neg : Bool) (s : String) (hs : NoSignPrefix s) :
    Render.render (constModuleAst .i64 (ascribed .i64 (signed neg (.int s)))) =
      .ok (constModuleText "i64" ("(" ++ signedText neg s ++ " : i64)")) := by
  have hr := stringLit_run
  obtain ⟨h1, h2, h3⟩ := hs
  cases neg <;>
  · refine (show Render.render _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [typeName_zero, funcName_zero, hr, Convert.stringAttr, Convert.ident, Located.noLoc,
      Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced, Instr.ofDesc,
      Render.startsWithBlock, String.append_assoc, toString, constModuleText, signedText, ascribed,
      signed, Render.isBlockLike]
    rw [← String.toList_inj]
    simp [h1, h2, h3, Render.paren, Render.unOp, Render.pUnary, Render.pStmt, Render.pAssign]

set_option linter.unusedSimpArgs false in
theorem render_f32 (neg : Bool) (s : String) (hs : NoSignPrefix s) :
    Render.render (constModuleAst .f32 (ascribed .f32 (signed neg (.float s)))) =
      .ok (constModuleText "f32" ("(" ++ signedText neg s ++ " : f32)")) := by
  have hr := stringLit_run
  obtain ⟨h1, h2, h3⟩ := hs
  cases neg <;>
  · refine (show Render.render _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [typeName_zero, funcName_zero, hr, Convert.stringAttr, Convert.ident, Located.noLoc,
      Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced, Instr.ofDesc,
      Render.startsWithBlock, String.append_assoc, toString, constModuleText, signedText, ascribed,
      signed, Render.isBlockLike]
    rw [← String.toList_inj]
    simp [h1, h2, h3, Render.paren, Render.unOp, Render.pUnary, Render.pStmt, Render.pAssign]

set_option linter.unusedSimpArgs false in
theorem render_f64 (neg : Bool) (s : String) (hs : NoSignPrefix s) :
    Render.render (constModuleAst .f64 (signed neg (.float s))) =
      .ok (constModuleText "f64" (signedText neg s)) := by
  have hr := stringLit_run
  obtain ⟨h1, h2, h3⟩ := hs
  cases neg <;>
  · refine (show Render.render _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [typeName_zero, funcName_zero, hr, Convert.stringAttr, Convert.ident, Located.noLoc,
      Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced, Instr.ofDesc,
      Render.startsWithBlock, String.append_assoc, toString, constModuleText, signedText, ascribed,
      signed, Render.isBlockLike]
    rw [← String.toList_inj]
    simp [h1, h2, h3, Render.paren, Render.unOp, Render.pUnary, Render.pStmt, Render.pAssign]

theorem noSignPrefix_repr (n : Nat) : NoSignPrefix (toString n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simpa using not_prefix_toDigits (by decide) n

theorem intLit_i64 (b : BitVec 64) :
    Convert.intLit .i64 b = ascribed .i64 (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))) := by
  have e : Convert.intLit .i64 b =
      Convert.mk (.cast (if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat))) (.ascribed .i64)) := rfl
  rw [e]
  by_cases h : b.toInt < 0
  · have e2 : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp [h, e2, ascribed, signed]
  · have e2 : b.toInt.natAbs = b.toInt.toNat := by omega
    simp [h, e2, ascribed, signed]

theorem floatLit_f32 (b : BitVec 32) :
    Convert.floatLit .f32 b = ascribed .f32 (signed (floatNeg 8 23 b.toNat) (.float (floatMag 8 23 b.toNat))) := by
  rfl

theorem floatLit_f64 (b : BitVec 64) :
    Convert.floatLit .f64 b = signed (floatNeg 11 52 b.toNat) (.float (floatMag 11 52 b.toNat)) := by
  rfl

theorem noSignPrefix_floatMagnitude (e m b : Nat) : NoSignPrefix (Convert.floatMagnitude e m b) := by
  unfold Convert.floatMagnitude
  simp only []
  refine ⟨?_, ?_, ?_⟩ <;> split <;> split <;> simp [toString] <;> split_ifs <;> simp

theorem noSignPrefix_floatMag (e m b : Nat) : NoSignPrefix (floatMag e m b) :=
  noSignPrefix_floatMagnitude _ _ _

theorem signedText_intSpelling {N : Nat} (b : BitVec N) :
    signedText (decide (b.toInt < 0)) (toString b.toInt.natAbs) = Literal.intSpelling b := by
  unfold signedText Literal.intSpelling
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp [h, e]
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp [h, e]

theorem decompile_constI64 (b : BitVec 64) :
    Convert.decompile (constI64 b) = .ok (constModuleAst .i64 (Convert.intLit .i64 b)) := by
  with_unfolding_all rfl

theorem decompile_constF32 (b : BitVec 32) :
    Convert.decompile (constF32 b) = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) := by
  with_unfolding_all rfl

theorem decompile_constF64 (b : BitVec 64) :
    Convert.decompile (constF64 b) = .ok (constModuleAst .f64 (Convert.floatLit .f64 b)) := by
  with_unfolding_all rfl

theorem render_constI64 (b : BitVec 64) :
    Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) =
      .ok (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) := by
  rw [intLit_i64, render_i64 _ _ (noSignPrefix_repr _), signedText_intSpelling]

theorem render_constF32 (b : BitVec 32) :
    Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      .ok (constModuleText "f32"
        ("(" ++ signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ " : f32)")) := by
  rw [floatLit_f32, render_f32 _ _ (noSignPrefix_floatMag _ _ _)]

theorem render_constF64 (b : BitVec 64) :
    Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) =
      .ok (constModuleText "f64" (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))) := by
  rw [floatLit_f64, render_f64 _ _ (noSignPrefix_floatMag _ _ _)]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
