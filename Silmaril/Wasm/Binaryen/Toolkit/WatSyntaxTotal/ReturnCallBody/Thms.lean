module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Readback

/-! # Tail-call bodies: read-back

**Direct `return_call` is a prefix inverse** (`returnCall_prefix`). For every function index
`x`, the canonical tokens `[return_call, x]` are read back by the canonical sequence parser as
`.returnCall x`, whatever follows. This uses the parser's direct `return_call` arm
(`ReturnCallParse`), and it is the reusable per-instruction fact for other profiles.

**Module read-back** (`returnCallFunctionsExports_canonicalReadback`). Every
`ReturnCallFunctionsExports` module round-trips exactly through production `canonicalReadback?`:
* the canonical builder `moduleSyntax?`;
* the renderer `renderWatDocument?`;
* the full lexer `sexpWatFullExec? .core3`;
* `parseSupported?`.

The profile is `SelectBody`'s plus direct `return_call`, at any depth in numeric `block`/`if`.
`return_call_indirect` and `return_call_ref` are not covered. Indices, operand stacks, result
types and tail-call type agreement are not checked: this is text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **Direct `return_call`** reads back as a prefix of any canonical sequence. -/
theorem returnCall_prefix (x : FuncIdx) : PrefixInverse (.returnCall x) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.returnCall_prefix x

/-- **Executable round trip** of every `ReturnCallFunctionsExports` module. -/
theorem returnCallFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : ReturnCallFunctionsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.returnCallFunctionsExports_canonicalReadback h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
