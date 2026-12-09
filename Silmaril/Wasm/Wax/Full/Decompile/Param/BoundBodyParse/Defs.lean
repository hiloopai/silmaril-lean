module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs

@[expose] public section

/-! # The two-parameter `run` module with a general statement body

The module, for an integer type `T` and a body token window `body` (statements with their `;`),
is
```
type t_0 = fn(T, T) -> T;
#[export = "run"]
fn f_0: t_0(x_0: T, x_1: T) -> T {
    body
}
```
followed by the end of file. Its token kinds are `boundModKinds T body`, and its expected AST,
for body statements `ws`, is `boundModuleAst T ws`. The function header binds the parameters
`x_0` and `x_1`. The operator-tree module is the one-statement case
(`treeAst T e = boundModuleAst T [e.wax]`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- The 34 tokens before the body: the type line, the export attribute and the header with
`{`. -/
def boundPrefixKinds (t : Silmaril.Wasm.IntType) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .ident (tyName t), .comma, .ident (tyName t),
    .rparen, .arrow, .ident (tyName t), .semi,
   .sharp, .lbracket, .ident "export", .equal, .string "run".toUTF8.toList, .rbracket,
   .fn, .ident (Convert.funcName 0), .colon, .ident "t_0", .lparen,
    .ident (Convert.localName 0), .colon, .ident (tyName t), .comma,
    .ident (Convert.localName 1), .colon, .ident (tyName t), .rparen, .arrow, .ident (tyName t),
    .lbrace]

/-- The token kinds of the two-parameter module with body window `body`, then the end of file. -/
def boundModKinds (t : Silmaril.Wasm.IntType) (body : List Token) : List Token :=
  boundPrefixKinds t ++ body ++ [.rbrace, .eof]

/-- The two-parameter `run` module with body statements `ws`. -/
def boundModuleAst (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) : Module Loc :=
  let vt := Convert.numType (.int t)
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[Convert.L (none, vt), Convert.L (none, vt)], [vt]⟩, none, true, none, none⟩ :
        SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, ws) [Convert.stringAttr "export" "run"])]

/-- A body parser hypothesis from a minimum statement fuel: at every statement fuel `n ≥ d` (the
fuel `StmtSeq` passes to `statement`), the body window from
cursor `34` is a `StmtSeq` whose statements relocate to `ws`. -/
def BoundStmtsFrom (ts : Array LToken) (body : List Token) (ws : List (Instr Loc)) (d : Nat) :
    Prop :=
  ∀ n, d ≤ n → ∃ es, StmtSeq ts n 34 es (34 + body.length) ∧ es.map (relocInstr Loc.dummy) = ws

/-- The recursive call `f_0(x_0, x_1)` over the bound parameters. -/
def recCall : CallSpec := (Convert.funcName 0, Convert.localName 0, [Convert.localName 1])

/-- The body `let x_2: T = e; return x_2;` for an operator tree `e` over the parameters. -/
def letRetKinds (t : Silmaril.Wasm.IntType) (e : OpTree) : List Token :=
  [.let_, .ident (Convert.localName 2), .colon, .ident (tyName t), .equal] ++ e.kinds 0 ++
    [.semi, .return_, .ident (Convert.localName 2), .semi]

/-- The expected statements of `letRetKinds t e`. -/
def letRetWax (t : Silmaril.Wasm.IntType) (e : OpTree) : List (Instr Loc) :=
  [Convert.mk (.let_ [(some (Convert.ident (Convert.localName 2)), some (Convert.numType (.int t)))]
      (some e.wax)),
   Convert.mk (.return_ (some (Convert.mk (.get (Convert.ident (Convert.localName 2))))))]

end Silmaril.Wasm.Wax.Full.Decompile.Param
