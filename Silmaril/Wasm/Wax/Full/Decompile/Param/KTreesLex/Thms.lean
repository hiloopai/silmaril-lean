module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Thms
public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLex

/-! # Production lex of every rendered module of constant-tree functions with direct calls

These hold for **every** list `fs` of (export name, function) pairs in the generated `ktreesAst`
profile, with no hypotheses. They cover every function index, both widths and every `KTree` body.

* `lex_ktreesText`: production `lex` (UTF-8 decoding, then `Lex.run`) of the UTF-8 bytes of
  `ktreesText fs` succeeds, and the token kinds are `ktreesKinds fs`. These are both type lines,
  then each function's field (`kfieldKinds`), then the end of file.
* `lex_render_ktreesAst`: the same for the text that production `Render.render` returns for
  `ktreesAst fs`. Rendering is `KTreesRender.render_ktreesAst`.

**Export names: no input-name restriction.** This is proved for every name. It is not inferred
from the totality of rendering. `Render.stringLit` prints a name's UTF-8 bytes as ASCII
characters and escapes. The `Many*` lexer lemma `StringLit.step_stringLit` reads that printed
literal back as one `.string` token carrying exactly those bytes, for any byte list, as in
`LexInt.lexManyConstText`. Each function body is #9129's `KTreeRead.seg_ktree`, with `;` as
its follower. The type lines and each function's signature, through `{` and the body's
indentation, are fixed segments built from the lexer step lemmas.

**Not covered here.** Parsing the tokens (`parseTokens`), and the up-to-location read-back of
the module, are the next increment. Lowering and Wasm binary APIs are not covered.
`KTrees.Defs` is used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Lex** the module text, for every list of functions and export names. -/
theorem lex_ktreesText (fs : List (String × KFn)) :
    ∃ ts, lex (ktreesText fs).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) = ktreesKinds fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLex.lex_ktreesText fs

/-- **Render, then lex**, through the production endpoints. -/
theorem lex_render_ktreesAst (fs : List (String × KFn)) :
    ∃ txt ts, Render.render (ktreesAst fs) = .ok txt ∧ lex txt.toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ktreesKinds fs :=
  ⟨_, _, render_ktreesAst fs, (lex_ktreesText fs).choose_spec⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
