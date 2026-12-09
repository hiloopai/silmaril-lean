module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyPrefix.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst

/-! # The production `lex` of the list template

`lexManyConstText` proves the lexer obligation `Decompile.Param.Task.lexManyConstText fs`
(`Decompile.Param.ManyPrefix.Defs`). For every list `fs` of exported `i32` constants, production `lex` of the rendered
source `manyConstText fs` succeeds, and the kinds of its tokens are `manyKinds fs`. There are no
hypotheses: every export name is allowed, including names with quotes, backslashes, control or
non-ASCII bytes, and so is any number of functions.

The proof chains production `Lex.step`s (`Proofs/…/LexInt/ManyConst.lean`) through the type
line and then each function field. Each export name is read back by
`LexInt.StringLit.step_stringLit`. The function name is the identifier `f_<i>`. The literal is
an optional `-` followed by `LexInt.step_int`. Each step consumes at least one scalar, so the
fuel `lex` supplies is enough.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The lexer obligation of the list template**, for every `fs`. -/
theorem lexManyConstText (fs : List (String × BitVec 32)) :
    Decompile.Param.Task.lexManyConstText fs :=
  Proofs.Wasm.Wax.Full.LexInt.ManyConst.lexManyConstText fs

end Silmaril.Wasm.Wax.Full.LexInt
