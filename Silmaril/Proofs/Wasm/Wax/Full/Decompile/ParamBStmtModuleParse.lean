module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse

@[expose] public section

/-! # Proofs: render, lex and parse the two-parameter module with a generated statement body -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem kinds_toB (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    (GStmt.toB s).kinds t = (GStmt.lex t s).kinds ++ [.semi]
  | .call c => by
    have := CallModuleParse.callStmtKinds_genSpec c []
    simpa [GStmt.toB, BStmt.kinds, GStmt.lex, callLitKinds] using this
  | .letTree k e => by simp [GStmt.toB, BStmt.kinds, GStmt.lex]
  | .setTree k e => by simp [GStmt.toB, BStmt.kinds, GStmt.lex]
  | .retTree e => by simp [GStmt.toB, BStmt.kinds, GStmt.lex]
  | .retName k => by simp [GStmt.toB, BStmt.kinds, GStmt.lex]
  | .tree e => by simp [GStmt.toB, BStmt.kinds, GStmt.lex]

theorem bodyKinds_toB (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    bodyKinds t ((s :: ss).map GStmt.toB) =
      stmtsKinds (GStmt.lex t s) (ss.map (GStmt.lex t)) ++ [.semi] := by
  induction ss generalizing s with
  | nil => simp [bodyKinds, stmtsKinds, kinds_toB]
  | cons s' ss ih =>
    have h := ih s'
    simp only [bodyKinds, List.map_cons, List.flatMap_cons] at h ⊢
    rw [h, kinds_toB]
    simp [stmtsKinds]

theorem tree_render (n p : Nat) (hp : p ≤ 5) (e : OpTree) :
    Render.expr n p e.wax = .ok (String.ofList (opText 0 e)) := by
  have hb := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e p
  rwa [Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.opText_low hp] at hb

set_option linter.unusedSimpArgs false in
theorem render_stmt (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    Render.expr 1 Render.pStmt ((GStmt.toB s).wax t) = .ok (String.ofList (GStmt.lex t s).text)
  | .call c => by
    simp only [GStmt.toB, BStmt.wax, GStmt.lex, CallModuleParse.callWax_genSpec]
    exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.render_gen 1 _ _ (by decide)
  | .letTree k e => by
    have hb2 := tree_render 1 2 (by decide) e
    have hbA := tree_render 1 Render.pAssign (by decide) e
    cases t <;>
    simp [GStmt.toB, BStmt.wax, GStmt.lex, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Render.valType, Convert.numType,
      hb2, hbA, bind, Except.bind, pure, Except.pure, tyName] <;>
    (rw [← String.toList_inj]; simp)
  | .setTree k e => by
    have hb2 := tree_render 1 2 (by decide) e
    have hbA := tree_render 1 Render.pAssign (by decide) e
    simp [GStmt.toB, BStmt.wax, GStmt.lex, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Render.paren, Render.pStmt,
      Render.pAssign, hb2, hbA, bind, Except.bind, pure,
      Except.pure]
    rw [← String.toList_inj]; simp
  | .retTree e => by
    have hb2 := tree_render 1 2 (by decide) e
    have hbA := tree_render 1 Render.pAssign (by decide) e
    simp [GStmt.toB, BStmt.wax, GStmt.lex, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.paren, Render.pStmt, hb2, hbA, bind,
      Except.bind, pure, Except.pure]
    rw [← String.toList_inj]; simp
  | .retName k => by
    simp [GStmt.toB, BStmt.wax, GStmt.lex, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Render.paren, Render.pStmt, bind,
      Except.bind, pure, Except.pure]
    rw [← String.toList_inj]; simp
  | .tree e => by
    simpa [GStmt.toB, BStmt.wax, GStmt.lex] using tree_render 1 Render.pStmt (by decide) e

theorem startsWithBlock_stmt (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    Render.startsWithBlock ((GStmt.toB s).wax t) = false
  | .call c => by
    simp [GStmt.toB, BStmt.wax, callWax, genSpec, Convert.mk, Instr.noLoc, Instr.ofDesc,
      Render.startsWithBlock, Render.isBlockLike]
  | .letTree k e => rfl
  | .setTree k e => rfl
  | .retTree e => rfl
  | .retName k => rfl
  | .tree e => Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.startsWithBlock_wax e

theorem stmts_gen (t : Silmaril.Wasm.IntType) : ∀ ss : List GStmt,
    Render.stmts 1 (ss.map fun s => (GStmt.toB s).wax t) =
      .ok (String.ofList (ss.flatMap fun s => "    ".toList ++ (GStmt.lex t s).text ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | s :: ss => by
    simp only [List.map_cons, Render.stmts, render_stmt t s, startsWithBlock_stmt t s,
      stmts_gen t ss, bind, Except.bind, pure, Except.pure]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp [Render.indent]

theorem shift_stmts : ∀ ss : List LexStmt,
    ";\n".toList ++ ss.flatMap (fun e => "    ".toList ++ e.text ++ [';', '\n']) =
      ss.flatMap (fun e => ";\n    ".toList ++ e.text) ++ ";\n".toList
  | [] => rfl
  | e :: es => by
    have ih := shift_stmts es
    simp only [List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [← ih]
    simp

theorem render_gstmts (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    Render.render (boundModuleAst t ((s :: ss).map fun s => (GStmt.toB s).wax t)) =
      .ok (String.ofList ((modPrefix t).toList ++
        stmtsLit (GStmt.lex t s) (ss.map (GStmt.lex t)) ++ ";\n}\n".toList)) := by
  have hs := stmts_gen t (s :: ss)
  have hrest : String.ofList ((s :: ss).flatMap fun s =>
        "    ".toList ++ (GStmt.lex t s).text ++ [';', '\n']) =
      "    " ++ String.ofList ((GStmt.lex t s).text ++ [';', '\n'] ++
        ss.flatMap fun s => "    ".toList ++ (GStmt.lex t s).text ++ [';', '\n']) := by
    rw [← String.toList_inj]; simp
  rw [hrest] at hs
  rw [CallModuleParse.render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  have h2 := congrArg (· ++ ['}', '\n']) (shift_stmts (ss.map (GStmt.lex t)))
  simp only [List.flatMap_map] at h2
  simp [stmtsLit, List.flatMap_map]
  simp only [List.append_assoc] at h2 ⊢
  simpa using h2

theorem parseString_render_gstmts (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ str p, Render.render (boundModuleAst t ((s :: ss).map fun s => (GStmt.toB s).wax t)) =
        .ok str ∧ parseString str = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((s :: ss).map fun s => (GStmt.toB s).wax t) := by
  obtain ⟨ts, hl, hk⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun.lex_boundStmtModule t
    (GStmt.lex t s) (ss.map (GStmt.lex t))
    (Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt.stmtLex_gen t s)
    (by
      intro e he
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp he
      exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt.stmtLex_gen t g)
  rw [← bodyKinds_toB] at hk
  obtain ⟨p, hp, hrel⟩ := parseTokens_bstmts (t := t) ((s :: ss).map GStmt.toB) hk
  refine ⟨_, p, render_gstmts t s ss, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  rw [hrel, List.map_map]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtModuleParse
