module

public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule

/-! # Lex a statement run, and the `run` modules around it

This is the reusable statement-family interface. Each statement provides `StmtLex`: its text
starts with a non-space scalar, is ASCII, and is read by production `Lex.run` as its kinds
whenever it is followed by `;`. Then:

* `seg_stmts`: the run `s₁;\n    s₂; … sₙ` (`stmtsLit s ss`), followed by `;`, is read as
  `stmtsKinds s ss`, the statements' kinds separated by `;`. The newline and indentation between
  statements are trivia.
* `lex_stmtModule`: the parameterless `run` module (`numPrefix T`, any `SType`) around the run.
  Production `lex` gives `constModKinds T (stmtsKinds s ss)`.
* `lex_boundStmtModule`: the two-parameter module (`modPrefix T`, integer `T`), giving
  `boundModKinds T (stmtsKinds s ss ++ [;])`.

A new statement family needs only its statements' `StmtLex` facts, plus an equation between its
token list and `stmtsKinds`. Instances: generated flat calls, and the typed `let` / `return`
(`LetRet`). The runs here are non-empty. This is lexing only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **A statement run** before its last `;`. -/
theorem seg_stmts {src : LexSource} (s : LexStmt) (ss : List LexStmt) (hs : StmtLex s)
    (hss : ∀ e ∈ ss, StmtLex e) {pre post : List Char}
    (h : src.chars.toList = pre ++ stmtsLit s ss ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (stmtsLit s ss).length) n (stmtsKinds s ss) :=
  Proofs.Wasm.Wax.Full.LexInt.StmtRun.seg_stmts s ss hs hss h

/-- **The parameterless `run` module** around a statement run. -/
theorem lex_stmtModule (st : Fragment.ParseGrammar.Proofs.GL.SType) (s : LexStmt)
    (ss : List LexStmt) (hs : StmtLex s) (hss : ∀ e ∈ ss, StmtLex e) :
    ∃ ts, lex (String.ofList ((numPrefix st.name).toList ++ stmtsLit s ss ++
        ";\n}\n".toList)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = constModKinds st.name (stmtsKinds s ss) :=
  Proofs.Wasm.Wax.Full.LexInt.StmtRun.lex_stmtModule st.name
    (Proofs.Wasm.Wax.Full.LexInt.CallModule.tyNameOk_st st) s ss hs hss

/-- **The two-parameter `run` module** around a statement run. -/
theorem lex_boundStmtModule (t : Silmaril.Wasm.IntType) (s : LexStmt) (ss : List LexStmt)
    (hs : StmtLex s) (hss : ∀ e ∈ ss, StmtLex e) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ stmtsLit s ss ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (stmtsKinds s ss ++ [.semi]) :=
  Proofs.Wasm.Wax.Full.LexInt.StmtRun.lex_boundStmtModule t s ss hs hss

end Silmaril.Wasm.Wax.Full.LexInt
