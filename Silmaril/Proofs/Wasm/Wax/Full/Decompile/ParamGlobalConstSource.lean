module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

/-! # Proofs: rendering the immutable `i32` constant-global module -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem globalName_zero : Convert.globalName 0 = "g_0" := by
  simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem gConstAst_eq (b : BitVec 32) :
    gConstAst b = if b.toInt < 0 then gAstNeg (-b.toInt).toNat else gAstPos b.toInt.toNat := by
  have e : Convert.unascribe (Convert.intLit .i32 b) =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := by
    have e0 : Convert.intLit .i32 b =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]; split <;> rfl
  unfold gConstAst gAstNeg gAstPos
  rw [e]
  split <;> rfl

theorem render_gAstPos (n : Nat) : Render.render (gAstPos n) =
    .ok ("type t_0 = fn() -> i32;\nconst g_0: i32 = " ++ toString n ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n") := by
  refine (show Render.render (gAstPos n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, Convert.stringAttr,
    Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc, Render.indent,
    Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc, toString]
  rw [← String.toList_inj]
  simp

theorem render_gAstNeg (n : Nat) : Render.render (gAstNeg n) =
    .ok ("type t_0 = fn() -> i32;\nconst g_0: i32 = -" ++ toString n ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n") := by
  refine (show Render.render (gAstNeg n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, Convert.stringAttr,
    Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc, Render.indent,
    Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc, toString]
  rw [← String.toList_inj]
  simp [not_prefix_toDigits (c := '-') (by decide), not_prefix_toDigits (c := '+') (by decide),
    not_prefix_toDigits (c := '!') (by decide), Render.paren, Render.unOp, Render.pUnary,
    Render.pAssign, Nat.repr_eq_ofList_toDigits]

theorem render_gConstAst (b : BitVec 32) : Render.render (gConstAst b) = .ok (gConstText b) := by
  rw [gConstAst_eq, gConstText, litText, Literal.intSpelling]
  split
  · rw [render_gAstNeg, String.append_assoc]
    rfl
  · exact render_gAstPos _

theorem sourcePrefix_of (b : BitVec 32)
    (hlex : lex (gConstText b).toUTF8 = .ok (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)))
    (hparse : ∃ p, parseTokens (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
      SameUpToLoc p (gConstAst b)) :
    ∃ p, RoundTrip.sourcePrefix (gConstI32 b) = .ok p ∧ SameUpToLoc p (gConstAst b) := by
  obtain ⟨p, hp, hs⟩ := hparse
  have hps : parseString (gConstText b) = .ok p := by
    simp only [parseString, parseBytes, hlex]
    exact hp
  exact ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_gConstI32 b) (render_gConstAst b) hps,
    hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstSource
