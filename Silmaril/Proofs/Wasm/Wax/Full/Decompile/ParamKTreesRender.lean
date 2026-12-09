module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMany
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Proofs: production render of a module of constant-tree functions with direct calls -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesRender

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem isBlockLike_kwax {t : Silmaril.Wasm.IntType} : ∀ c : KTree t,
    Render.isBlockLike c.wax = false
  | .param _ => rfl
  | .lit b => by
    cases t
    · show Render.isBlockLike (signed _ _) = false; unfold signed; split <;> rfl
    · rfl
  | .bin o _ _ => by cases o <;> rfl
  | .call _ _ _ => rfl

theorem startsWithBlock_kwax {t : Silmaril.Wasm.IntType} : ∀ c : KTree t,
    Render.startsWithBlock c.wax = false
  | .param _ => rfl
  | .lit b => by
    cases t
    · show Render.startsWithBlock (signed _ _) = false; unfold signed; split <;> rfl
    · show Render.startsWithBlock (ascribed _ (signed _ _)) = false
      unfold ascribed signed; split <;> rfl
  | .bin o a _ => by
    have ha := startsWithBlock_kwax a
    have hb := isBlockLike_kwax a
    cases o <;>
    simp [KTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.method, Render.startsWithBlock, ha, hb] <;> rfl
  | .call _ _ _ => rfl

set_option linter.unusedSimpArgs false in
theorem field_type (t : Silmaril.Wasm.IntType) :
    Render.field (binTypeField t).desc = .ok (ktypeText t) := by
  cases t <;>
  · refine (show Render.field _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp [ktypeText, tyNum, tyName, Convert.typeName, toString, Convert.ident, Convert.L,
      Located.noLoc, Convert.numType]
    rw [← String.toList_inj]; simp
    decide

theorem stmts_body (n : Nat) {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Render.stmts n [c.wax] =
      .ok (Render.indent n ++ String.ofList (c.text Render.pStmt) ++ ";\n") := by
  simp [Render.stmts, KTreeRead.render_ktree, startsWithBlock_kwax, bind, Except.bind, pure,
    Except.pure]

theorem funcType_two (t : Silmaril.Wasm.IntType) :
    Render.funcType
      { params := [{ desc := (some (Convert.ident (Convert.localName 0)),
            Convert.numType (Silmaril.Wasm.NumType.int t)), loc := Loc.dummy },
          { desc := (some (Convert.ident (Convert.localName 1)),
            Convert.numType (Silmaril.Wasm.NumType.int t)), loc := Loc.dummy }],
        results := [Convert.numType (Silmaril.Wasm.NumType.int t)] } =
      .ok ("(x_0: " ++ tyName t ++ ", x_1: " ++ tyName t ++ ") -> " ++ tyName t) := by
  cases t <;>
  · refine (show Render.funcType _ = .ok _ from by with_unfolding_all rfl).trans ?_
    congr 1
    simp only [Convert.ident, Convert.L, Located.noLoc, toString,
      Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.localName_zero,
      Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.localName_one]
    simp [tyName]

theorem attributes_export (name : String) :
    Render.attributes [Convert.stringAttr "export" name] =
      .ok ("#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]\n") := by
  refine (show Render.attributes _ = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [Convert.stringAttr, String.append_assoc, toString]

set_option linter.unusedSimpArgs false in
theorem field_kfn (i : Nat) (f : KFn) (name : String) :
    Render.field (ktreeFnField i f name).desc = .ok (kfieldText i f name) := by
  obtain ⟨t, c⟩ := f
  have hs := stmts_body 1 c
  simp only [ktreeFnField, Convert.L, Located.noLoc, Render.field, hs, funcType_two,
    attributes_export, bind, Except.bind, pure, Except.pure]
  congr 1
  simp [kfieldText, Convert.ident, Located.noLoc, Convert.L, Render.braced, Render.indent,
    toString]
  rw [← String.toList_inj]; simp

theorem render_ktreesAst (fs : List (String × KFn)) :
    Render.render (ktreesAst fs) = .ok (ktreesText fs) := by
  unfold Render.render ktreesAst
  rw [List.mapM_cons, field_type, List.mapM_cons, field_type, List.mapM_map]
  rw [mapM_ok (G := fun (x : (String × KFn) × Nat) => kfieldText x.2 x.1.2 x.1.1)
    (fun x _ => by obtain ⟨p, i⟩ := x; exact field_kfn i p.2 p.1)]
  simp only [bind, Except.bind, pure, Except.pure, String.join_cons, ktreesText,
    String.append_assoc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesRender
