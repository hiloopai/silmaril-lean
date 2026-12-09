module

meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParseTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile

meta section

private def x : STree := .local 0
private def y : STree := .local 1
private def inner : STree := .ite x (.blk y) x
private def outer : STree := .ite inner (.bin .add inner y) (.bin .sub x inner)

-- The literal condition starts with `if` and rotates by a `do` argument. The then-arm
-- uses the statement parentheses around an if-headed `+`; the else-arm's `-` needs none.
private def body : String :=
  "if if x_0 => i32 { do i32 { x_1; }; } else { x_0; }.rotl(do i32 { x_1; }) => i32 { " ++
  "(if x_0 => i32 { do i32 { x_1; }; } else { x_0; } + x_1); } else { " ++
  "x_0 - if x_0 => i32 { do i32 { x_1; }; } else { x_0; }; }"

private def expected : STree := .ite (.bin .rotl inner (.blk y)) (.bin .add inner y) (.bin .sub x inner)

#guard ((parseString (modPrefix .i32 ++ body ++ ";\n}\n")).toOption.map
  (relocModule Loc.dummy)) == some (boundModuleAst .i32 [expected.wax])

#guard ((RoundTrip.sourcePrefix (treeMod .i32 (stCode (.blk outer)))).toOption.map
  (relocModule Loc.dummy)) == some (boundModuleAst .i32 [(STree.blk outer).wax])

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParseTests
