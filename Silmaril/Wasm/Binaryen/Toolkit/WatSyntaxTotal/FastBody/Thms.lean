module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FastBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FastBody.Readback

/-! # Fast-path bodies: read-back

**`nop`, `unreachable` and `drop` are prefix inverses** (`nop_prefix`, `unreachable_prefix`,
`drop_prefix`). Each is printed as one keyword, and the canonical sequence parser reads that
keyword back as exactly the instruction, whatever follows.

**Module read-back** (`fastFunctionsExports_canonicalReadback`). Every `FastFunctionsExports`
module round-trips exactly through production `canonicalReadback?`:
* the canonical builder `moduleSyntax?`;
* the renderer `renderWatDocument?`;
* the full lexer `sexpWatFullExec? .core3`;
* `parseSupported?`.

The profile is the union of `ReturnCallBody` and `CallGlobal`, plus `nop`, `unreachable` and
`drop`, closed under numeric `block`, `loop` and `if` together. Both profiles it extends are
included (`fastFunctionsExports_of_returnCall`, `fastFunctionsExports_of_call`).

**Not covered:** memory instructions, indirect and reference calls, `br_table` and typed
`select`. Indices, labels, operand stacks and result types are not checked: this is text
read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **`nop`** reads back as a prefix of any canonical sequence. -/
theorem nop_prefix : PrefixInverse .nop :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.nop_prefix

/-- **`unreachable`** reads back as a prefix of any canonical sequence. -/
theorem unreachable_prefix : PrefixInverse .unreachable :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.unreachable_prefix

/-- **`drop`** reads back as a prefix of any canonical sequence. -/
theorem drop_prefix : PrefixInverse .drop :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.drop_prefix

/-- **Executable round trip** of every `FastFunctionsExports` module. -/
theorem fastFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : FastFunctionsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.fastFunctionsExports_canonicalReadback h

/-- `ReturnCallBody` modules are fast-path modules. -/
theorem fastFunctionsExports_of_returnCall {m : Wasm.Module}
    (h : ReturnCallFunctionsExports m) : FastFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.fastFunctionsExports_of_returnCall h

/-- `CallGlobal` modules are fast-path modules. -/
theorem fastFunctionsExports_of_call {m : Wasm.Module} (h : CallFunctionsExports m) :
    FastFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.fastFunctionsExports_of_call h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
