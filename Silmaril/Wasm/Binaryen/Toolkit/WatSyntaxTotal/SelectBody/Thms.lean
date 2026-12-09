module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Readback

/-! # Select bodies: read-back

**Untyped `select` is a prefix inverse** (`select_prefix`). Its canonical tokens `[select]` are
read back by the canonical sequence parser as `.select none`, whatever follows. This uses the
parser's untyped `select` arm (`SelectParse`), and it is the reusable per-instruction fact for
other profiles.

**Module read-back** (`selectFunctionsExports_canonicalReadback`). Every
`SelectFunctionsExports` module round-trips exactly through production `canonicalReadback?`:
* the canonical builder `moduleSyntax?`;
* the renderer `renderWatDocument?`;
* the full lexer `sexpWatFullExec? .core3`;
* `parseSupported?`.

The profile is `NumericBody`'s plus untyped `select`, at any depth in numeric `block`/`if`.
Typed `select` is not covered: it still fails the canonical parser and goes to
`parseSupported?`'s fallback, about which nothing is proved here. Indices, operand stacks and
result types are not checked: this is text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **Untyped `select`** reads back as a prefix of any canonical sequence. -/
theorem select_prefix : PrefixInverse (.select none) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.select_prefix

/-- **Executable round trip** of every `SelectFunctionsExports` module. -/
theorem selectFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : SelectFunctionsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.selectFunctionsExports_canonicalReadback h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
