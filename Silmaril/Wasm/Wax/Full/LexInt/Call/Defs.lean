module

public import Silmaril.Wasm.Wax.Full.LexInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # Generated call syntax for the lexer lane

The decompiler names functions `f_j` (`Convert.funcName`) and locals `x_k` (`Convert.localName`),
and prints a direct call as `f_j(a₁, a₂, …)`. The renderer separates arguments with `", "`
(`Render.expr`'s `.call` case). `GenCall` is the nested shape:

* `var k`: the local `x_k`;
* `call j args`: the call `f_j(args)`, with any number of arguments, each itself a `GenCall`.

`GenCall.wax` is the Wax expression the decompiler builds (a local read, or `.call` of a
`.get` of `f_j`). `GenCall.text` is the printed text, and `GenCall.kinds` the expected token
kinds: `.ident` for each name, then `(`, the arguments separated by `,`, and `)`. The space
after each comma is trivia. `CallFollow c` is the set of scalars after a call or name that this
lane covers: a space, `)`, `,` or `;`.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- A generated name, or a direct call of a generated function on generated arguments. -/
inductive GenCall where
  | var (k : Nat)
  | call (j : Nat) (args : List GenCall)

mutual
/-- The printed text. -/
def GenCall.text : GenCall → List Char
  | .var k => (Decompile.Convert.localName k).toList
  | .call j args => (Decompile.Convert.funcName j).toList ++ '(' :: (GenCall.argsText args ++ [')'])

/-- The printed arguments, separated by `", "`. -/
def GenCall.argsText : List GenCall → List Char
  | [] => []
  | [a] => a.text
  | a :: b :: r => a.text ++ ',' :: ' ' :: GenCall.argsText (b :: r)
end

mutual
/-- The token kinds. -/
def GenCall.kinds : GenCall → List Token
  | .var k => [.ident (Decompile.Convert.localName k)]
  | .call j args => .ident (Decompile.Convert.funcName j) :: .lparen ::
      (GenCall.argsKinds args ++ [.rparen])

/-- The arguments' token kinds, separated by `,`. -/
def GenCall.argsKinds : List GenCall → List Token
  | [] => []
  | [a] => a.kinds
  | a :: b :: r => a.kinds ++ .comma :: GenCall.argsKinds (b :: r)
end

mutual
/-- The Wax expression: a local read, or a direct call of `f_j`. -/
def GenCall.wax : GenCall → Instr Loc
  | .var k => Decompile.Convert.mk (.get (Decompile.Convert.ident (Decompile.Convert.localName k)))
  | .call j args => Decompile.Convert.mk (.call
      (Decompile.Convert.mk (.get (Decompile.Convert.ident (Decompile.Convert.funcName j))))
      (GenCall.argsWax args))

/-- The arguments' Wax expressions. -/
def GenCall.argsWax : List GenCall → List (Instr Loc)
  | [] => []
  | a :: r => a.wax :: GenCall.argsWax r
end

/-- A scalar after a generated name or call: a space, `)`, `,` or `;`. -/
def CallFollow (c : Char) : Prop := c = ' ' ∨ c = ')' ∨ c = ',' ∨ c = ';'

end Silmaril.Wasm.Wax.Full.LexInt
