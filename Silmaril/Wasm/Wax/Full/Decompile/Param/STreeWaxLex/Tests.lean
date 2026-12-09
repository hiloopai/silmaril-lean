module

meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLexTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

meta section

private def x : STree := .local 0
private def y : STree := .local 1
private def inner : STree := .ite x y x
private def nested : STree := .bin .rotl (.ite inner (.blk y) x) inner

-- Only the outer rotation receives statement parentheses. The nested condition and
-- the rotation argument exercise a bare `if` in operand position.
private def innerKinds : List Token :=
  [.if_, .ident "x_0", .fatarrow, .ident "i32", .lbrace, .ident "x_1", .semi, .rbrace,
   .else_, .lbrace, .ident "x_0", .semi, .rbrace]

private def expected : List Token :=
  [.lparen, .if_] ++ innerKinds ++
  [.fatarrow, .ident "i32", .lbrace, .do_, .ident "i32", .lbrace,
   .ident "x_1", .semi, .rbrace, .semi, .rbrace,
   .else_, .lbrace, .ident "x_0", .semi, .rbrace, .dot, .ident "rotl", .lparen] ++
  innerKinds ++ [.rparen, .rparen]

private def productionKinds (e : STree) : Option (List Token) := do
  let text ← (Render.render (boundModuleAst .i32 [e.wax])).toOption
  let tokens ← (lex text.toUTF8).toOption
  pure (tokens.toList.map (·.tok))

#guard nested.stmtKinds == expected
#guard productionKinds nested == some (boundModKinds .i32 (expected ++ [.semi]))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLexTests
