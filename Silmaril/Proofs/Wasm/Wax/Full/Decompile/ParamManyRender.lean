module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNum
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTwo
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMany

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

set_option linter.unusedSimpArgs false in
theorem field_fn (i : Nat) (neg : Bool) (s name : String) (hs : NoSignPrefix s) :
    Render.field (constFnField i (signed neg (.int s)) name).desc =
      .ok (fnFieldText i (signedText neg s) name) := by
  obtain ⟨h1, h2, h3⟩ := hs
  cases neg <;>
  · refine (show Render.field _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [typeName_zero, Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk,
      Instr.noLoc, Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock,
      String.append_assoc, toString, fnFieldText, signedText, signed, Render.isBlockLike,
      constFnField]
    rw [← String.toList_inj]
    simp [h1, h2, h3, Render.paren, Render.unOp, Render.pUnary, Render.pStmt]

theorem field_type :
    Render.field (Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))])).desc =
      .ok "type t_0 = fn() -> i32;\n" := by
  refine (show Render.field _ = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, Convert.ident, Located.noLoc, Convert.L, toString]

theorem field_constFn (i : Nat) (p : String × BitVec 32) :
    Render.field (constFnField i (Convert.intLit .i32 p.2) p.1).desc =
      .ok (fnFieldText i (Literal.intSpelling p.2) p.1) := by
  rw [intLit_i32_signed, field_fn _ _ _ _ (noSignPrefix_repr _), signedText_intSpelling]

theorem render_many (fs : List (String × BitVec 32)) :
    Render.render (manyConstAst fs) = .ok (manyConstText fs) := by
  unfold Render.render manyConstAst
  rw [List.mapM_cons, field_type, List.mapM_map]
  rw [mapM_ok (G := fun (x : (String × BitVec 32) × Nat) => fnFieldText x.2 (Literal.intSpelling x.1.2) x.1.1)
    (fun x _ => by obtain ⟨p, i⟩ := x; exact field_constFn i p)]
  simp only [bind, Except.bind, pure, Except.pure, String.join_cons, manyConstText]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
