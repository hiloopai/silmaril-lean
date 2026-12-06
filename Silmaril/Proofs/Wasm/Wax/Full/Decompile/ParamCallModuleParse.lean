module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CallModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Call.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeModuleRender

@[expose] public section

/-! # Proofs: render, lex and parse the `run` module with generated flat call statements

* `callWax_genSpec`, `kinds_genSpec`, `callStmtKinds_genSpec`: #8791's call specification and
  token list, on generated flat calls, are `GenCall.wax` and `GenCall.kinds` (#8787), with `;`
  after each call.
* `render_bodyModule`, `stmts_calls`, `render_callModule`, `render_emptyModule`: production
  `Render.render` prints the module as #8798's lexer text (`numPrefix`, `callLit`, `;\n}\n`), or
  `emptyModuleText` for no statements.
* `parseString_render_callModule`, `parseString_render_callBody`: #8798's `lex_callModule` and
  `lex_emptyModule`, then #8791's `parseTokens_callBody`.
* `render_boundModule`, `render_boundCallModule`, `parseString_render_boundCalls`: the
  two-parameter module, with `lex_boundCallModule` and `BoundBodyParse.parseTokens_boundCalls`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

theorem callWax_genSpec (c : FlatCall) : callWax (genSpec c) = (flatCall c).wax := by
  obtain ⟨j, k, ks⟩ := c
  simp only [callWax, genSpec, flatCall, GenCall.wax, ← List.map_cons]
  rw [Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.argsWax_vars]

theorem kinds_genSpec (c : FlatCall) :
    (flatCall c).kinds = .ident (genSpec c).1 :: .lparen ::
      (ArgListParse.identArgKinds ((genSpec c).2.1 :: (genSpec c).2.2) ++ [.rparen]) := by
  obtain ⟨j, k, ks⟩ := c
  simp only [flatCall, GenCall.kinds, genSpec, ← List.map_cons]
  rw [Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.argsKinds_vars]

theorem callStmtKinds_genSpec : ∀ (c : FlatCall) (cs : List FlatCall),
    callStmtKinds ((c :: cs).map genSpec) = callLitKinds c cs ++ [.semi]
  | c, [] => by
    simp [callStmtKinds, callLitKinds, kinds_genSpec]
  | c, c' :: cs => by
    have ih := callStmtKinds_genSpec c' cs
    simp only [List.map_cons] at ih ⊢
    rw [callStmtKinds, ih]
    simp [callLitKinds, kinds_genSpec]

set_option linter.unusedSimpArgs false in
theorem render_bodyModule (st : SType) (es : List (Instr Loc)) (body : String)
    (hs : Render.stmts 1 es = .ok body) (hne : body ≠ "") :
    Render.render (bodyModuleAst st.full es) = .ok ("type t_0 = fn() -> " ++ st.name ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> " ++ st.name ++ " {\n" ++ body ++ "}\n") := by
  have hr := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.stringLit_run_chars
  cases st <;>
  simp [Render.render, bodyModuleAst, Render.field, Convert.L, Located.noLoc,
    Convert.ident, Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, hs, hne, Render.indent,
    Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr, Render.desc, typeName_zero,
    funcName_zero, SType.full, SType.name] <;>
  (rw [← String.toList_inj]; simp [hr])

theorem stmts_calls (n : Nat) : ∀ cs : List FlatCall,
    Render.stmts n (cs.map fun c => callWax (genSpec c)) =
      .ok (String.ofList (cs.flatMap fun c =>
        (Render.indent n).toList ++ (flatCall c).text ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | c :: cs => by
    have hg := render_gen n (flatCall c) Render.pStmt (by decide)
    have hsb : Render.startsWithBlock (flatCall c).wax = false := by
      simp [flatCall, GenCall.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock,
        Render.isBlockLike]
    have ih := stmts_calls n cs
    simp only [callWax_genSpec] at ih
    simp only [List.map_cons, Render.stmts, callWax_genSpec, hg, hsb, ih, bind,
      Except.bind, pure, Except.pure]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp

theorem shift : ∀ cs : List FlatCall,
    ";\n".toList ++ cs.flatMap (fun c => "    ".toList ++ (flatCall c).text ++ [';', '\n']) =
      cs.flatMap (fun c => ";\n    ".toList ++ (flatCall c).text) ++ ";\n".toList
  | [] => rfl
  | c :: cs => by
    have ih := shift cs
    simp only [List.flatMap_cons] at ih ⊢
    simp only [List.append_assoc] at ih ⊢
    rw [← ih]
    simp

theorem render_callModule (st : SType) (c : FlatCall) (cs : List FlatCall) :
    Render.render (bodyModuleAst st.full ((c :: cs).map fun c => callWax (genSpec c))) =
      .ok (String.ofList ((numPrefix st.name).toList ++ callLit c cs ++ ";\n}\n".toList)) := by
  rw [render_bodyModule st _ _ (stmts_calls 1 (c :: cs)) (by
    rw [ne_eq, ← String.toList_inj]; simp [Render.indent])]
  congr 1
  rw [← String.toList_inj]
  have hs := shift cs
  simp [numPrefix, String.toList_append, callLit, Render.indent]
  simp only [List.append_assoc] at hs ⊢
  have h2 := congrArg (· ++ ['}', '\n']) hs
  simpa using h2

theorem parseString_render_callModule (st : SType) (c : FlatCall) (cs : List FlatCall) :
    ∃ s p, Render.render (bodyModuleAst st.full ((c :: cs).map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p =
        bodyModuleAst st.full ((c :: cs).map fun c => callWax (genSpec c)) := by
  obtain ⟨ts, hl, hk⟩ := lex_callModule st c cs
  have hk' : ts.toList.map (·.tok) =
      stmtModKinds st.name (callStmtKinds ((c :: cs).map genSpec)) := by
    rw [hk, callStmtKinds_genSpec]
    simp [constModKinds, stmtModKinds]
  obtain ⟨p, hp, hrel⟩ := parseTokens_callBody (st := st) ((c :: cs).map genSpec) hk'
  refine ⟨_, p, render_callModule st c cs, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  rw [hrel, List.map_map]
  rfl

set_option linter.unusedSimpArgs false in
theorem render_emptyModule (st : SType) :
    Render.render (bodyModuleAst st.full []) = .ok (emptyModuleText st.name) := by
  have hr := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.stringLit_run_chars
  cases st <;>
  simp [Render.render, bodyModuleAst, Render.field, Convert.L, Located.noLoc,
    Convert.ident, Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, Render.stmts, Render.indent,
    Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr, Render.desc, typeName_zero,
    funcName_zero, SType.full, SType.name, emptyModuleText] <;>
  (rw [← String.toList_inj]; simp [hr])

/-- **Render, then `parseString`**, for every list of flat generated call statements. -/
theorem parseString_render_callBody (st : SType) : ∀ cs : List FlatCall,
    ∃ s p, Render.render (bodyModuleAst st.full (cs.map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (cs.map fun c => callWax (genSpec c))
  | [] => by
    obtain ⟨ts, hl, hk⟩ := lex_emptyModule st
    have hk' : ts.toList.map (·.tok) = stmtModKinds st.name (callStmtKinds []) := by
      rw [hk]; simp [stmtModKinds, callStmtKinds]
    obtain ⟨p, hp, hrel⟩ := parseTokens_callBody (st := st) ([] : List CallSpec) hk'
    exact ⟨_, p, render_emptyModule st, by simp only [parseString, parseBytes, hl, hp], by
      rw [hrel]; rfl⟩
  | c :: cs => parseString_render_callModule st c cs

/-! ## The two-parameter module -/

set_option linter.unusedSimpArgs false in
theorem render_boundModule (t : Silmaril.Wasm.IntType) (es : List (Instr Loc)) (rest : String)
    (hs : Render.stmts 1 es = .ok ("    " ++ rest)) :
    Render.render (boundModuleAst t es) =
      .ok (String.ofList ((modPrefix t).toList ++ rest.toList ++ "}\n".toList)) := by
  have hr := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.stringLit_run_chars
  have hne : ("    " ++ rest) ≠ "" := by
    rw [ne_eq, ← String.toList_inj]; simp
  cases t <;>
  simp [Render.render, boundModuleAst, Render.field, Convert.L, Located.noLoc,
    Convert.ident, Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, hs, hne, Render.indent,
    Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr, Render.desc, typeName_zero,
    funcName_zero, Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_zero,
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_one, modPrefix] <;>
  (rw [← String.toList_inj]; simp [hr])

theorem render_boundCallModule (t : Silmaril.Wasm.IntType) (c : FlatCall) (cs : List FlatCall) :
    Render.render (boundModuleAst t ((c :: cs).map fun c => callWax (genSpec c))) =
      .ok (String.ofList ((modPrefix t).toList ++ callLit c cs ++ ";\n}\n".toList)) := by
  have hs := stmts_calls 1 (c :: cs)
  have hrest : String.ofList ((c :: cs).flatMap fun c =>
        (Render.indent 1).toList ++ (flatCall c).text ++ [';', '\n']) =
      "    " ++ String.ofList ((flatCall c).text ++ [';', '\n'] ++
        cs.flatMap fun c => (Render.indent 1).toList ++ (flatCall c).text ++ [';', '\n']) := by
    rw [← String.toList_inj]; simp [Render.indent]
  rw [hrest] at hs
  rw [render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  have h2 := congrArg (· ++ ['}', '\n']) (shift cs)
  simp [callLit, Render.indent]
  simp only [List.append_assoc] at h2 ⊢
  simpa using h2

/-- **Render, then `parseString`**, the two-parameter module with call statements. -/
theorem parseString_render_boundCalls (t : Silmaril.Wasm.IntType) (c : FlatCall)
    (cs : List FlatCall) :
    ∃ s p, Render.render (boundModuleAst t ((c :: cs).map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((c :: cs).map fun c => callWax (genSpec c)) := by
  obtain ⟨ts, hl, hk⟩ :=
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule.lex_boundCallModule t c cs
  rw [← callStmtKinds_genSpec] at hk
  obtain ⟨p, hp, hrel⟩ := parseTokens_boundCalls (t := t) ((c :: cs).map genSpec) hk
  refine ⟨_, p, render_boundCallModule t c cs, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  rw [hrel, List.map_map]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse
