module

public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # The exported `run` function module with a general statement body

The module, for a result type `T` and a body token window `body` (statements with their `;`), is
```
type t_0 = fn() -> T;
#[export = "run"]
fn f_0: t_0() -> T {
    body
}
```
followed by the end of file. Its token kinds are `stmtModKinds T.name body`. Its expected AST,
for body statements `es`, is `bodyModuleAst T es`. The constant module is the one-statement case
(`constModuleAst T lit = bodyModuleAst T [lit]`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- The token kinds of the `run` function module with body window `body`, then the end of file. -/
def stmtModKinds (w : String) (body : List Token) : List Token :=
  numPrefixKinds w ++ body ++ [.rbrace, .eof]

/-- The `run` function module with result type `wt` and body statements `es`. -/
def bodyModuleAst (wt : ValType) (es : List (Instr Loc)) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [wt]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [wt]⟩) (none, es) [Convert.stringAttr "export" "run"])]

/-- A named call with identifier arguments: callee `f`, then a non-empty argument list. -/
abbrev CallSpec := String × String × List String

/-- The token kinds of call statements `f(x, …); g(y, …); …`. This is the explicit shape for
lexer composition. -/
def callStmtKinds : List CallSpec → List Token
  | [] => []
  | (f, x, xs) :: cs => .ident f :: .lparen ::
      (ArgListParse.identArgKinds (x :: xs) ++ .rparen :: .semi :: callStmtKinds cs)

/-- The decompiler's AST of the call `f(x, …)` over local reads. -/
def callWax : CallSpec → Instr Loc
  | (f, x, xs) => Convert.mk (.call (Convert.mk (.get (Convert.ident f)))
      ((x :: xs).map fun y => Convert.mk (.get (Convert.ident y))))

/-- A body parser hypothesis from a minimum statement fuel: at every statement fuel `n ≥ d` (the
fuel `StmtSeq` passes to `statement`), the body window from
cursor `24` is a `StmtSeq` whose statements relocate to `ws`. -/
def BodyStmtsFrom (ts : Array LToken) (body : List Token) (ws : List (Instr Loc)) (d : Nat) :
    Prop :=
  ∀ n, d ≤ n → ∃ es, StmtSeq ts n 24 es (24 + body.length) ∧ es.map (relocInstr Loc.dummy) = ws

end Silmaril.Wasm.Wax.Full.Decompile.Param
