module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # Proofs: rendering the parametric constant profile -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem run_bytes : "run".toByteArray.toList = [114, 117, 110] := by
  have h : "run" = String.ofList ['r', 'u', 'n'] := by simp
  rw [h, String.toByteArray_ofList, List.utf8Encode_eq_toByteArray]
  simp [String.utf8EncodeChar]
  with_unfolding_all decide

theorem stringLit_run : Render.stringLit "run".toByteArray.toList = "\"run\"" := by
  rw [run_bytes]
  simp [Render.stringLit]

theorem render_astPos (n : Nat) : Render.render (astPos n) =
    .ok ("type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    " ++
      toString n ++ ";\n}\n") := by
  refine (show Render.render (astPos n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, stringLit_run, Convert.stringAttr, Convert.ident,
    Located.noLoc, Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced,
    Instr.ofDesc, Render.startsWithBlock, String.append_assoc, toString]
  rw [← String.toList_inj]
  simp

theorem not_prefix_toDigits {c : Char} (hc : c.isDigit = false) (n : Nat) :
    ¬ [c] <+: Nat.toDigits 10 n := by
  intro h
  have hm : c ∈ Nat.toDigits 10 n := h.subset (by simp)
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
  rw [hc] at this
  exact absurd this (by decide)

theorem render_astNeg (n : Nat) : Render.render (astNeg n) =
    .ok ("type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    -" ++
      toString n ++ ";\n}\n") := by
  refine (show Render.render (astNeg n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, stringLit_run, Convert.stringAttr, Convert.ident,
    Located.noLoc, Convert.L, Convert.mk, Instr.noLoc, Render.indent, Render.braced,
    Instr.ofDesc, Render.startsWithBlock, String.append_assoc, toString]
  rw [← String.toList_inj]
  simp [not_prefix_toDigits (c := '-') (by decide), not_prefix_toDigits (c := '+') (by decide),
    not_prefix_toDigits (c := '!') (by decide), Render.paren, Render.unOp, Render.pUnary,
    Render.pStmt]

theorem constAst_eq (b : BitVec 32) :
    constAst b = if b.toInt < 0 then astNeg (-b.toInt).toNat else astPos b.toInt.toNat := by
  have e : Convert.intLit .i32 b =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := rfl
  unfold constAst astNeg astPos
  rw [e]
  split <;> rfl

/-- **Parametric render equation.** -/

theorem render_constAst (b : BitVec 32) : Render.render (constAst b) = .ok (constText b) := by
  rw [constAst_eq, constText, litText, Literal.intSpelling]
  split
  · rw [render_astNeg, String.append_assoc]
    rfl
  · exact render_astPos _

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
