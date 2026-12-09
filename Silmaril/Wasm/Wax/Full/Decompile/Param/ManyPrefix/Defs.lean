module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # The lexer obligation for the list template

`Task.lexManyConstText fs` is the lexer lane's statement for the list template: production `lex`
of the rendered list `manyConstText fs` succeeds, and the kinds of its tokens are
`manyKinds fs`. The token locations are left free. It is stated for every `fs` with no hypotheses:
the renderer escapes every byte of an export name that is not printable ASCII, or is `"` or `\`,
as `\xNN`, and the lexer reads those escapes back as the raw bytes.

Theorems stated in this topic take it as a hypothesis (`ManyPrefix.Thms`). The lexer lane proves
it for every `fs` (`LexInt.lexManyConstText` in `LexInt.ManyConst.Thms`), and `ManySource.Thms`
restates those theorems without it. `ManyParse.Tests` checks it on samples as executable
regressions.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The lexer obligation** (proved as `LexInt.lexManyConstText`). Production `lex` of
`manyConstText fs` yields tokens whose kinds are `manyKinds fs`. -/
def Task.lexManyConstText (fs : List (String × BitVec 32)) : Prop :=
  ∃ ts, lex (manyConstText fs).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) = manyKinds fs

end Silmaril.Wasm.Wax.Full.Decompile.Param
