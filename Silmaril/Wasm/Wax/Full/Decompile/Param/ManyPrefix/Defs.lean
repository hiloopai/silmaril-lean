module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # The open lexer obligation for the list template

`Task.lexManyConstText fs` is the statement the lexer lane still has to prove: production `lex`
of the rendered list `manyConstText fs` succeeds, and the kinds of its tokens are
`manyKinds fs`. The token locations are left free. It is stated for every `fs` with no hypotheses:
the renderer escapes every byte of an export name that is not printable ASCII, or is `"` or `\`,
as `\xNN`, and the lexer reads those escapes back as the raw bytes.

`ManyParse.Tests` checks this statement on samples, but it is not proved here. Theorems that need
it take it as a hypothesis (`ManyPrefix.Thms`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Open obligation (lexer lane).** Production `lex` of `manyConstText fs` yields tokens whose
kinds are `manyKinds fs`. -/
def Task.lexManyConstText (fs : List (String × BitVec 32)) : Prop :=
  ∃ ts, lex (manyConstText fs).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) = manyKinds fs

end Silmaril.Wasm.Wax.Full.Decompile.Param
