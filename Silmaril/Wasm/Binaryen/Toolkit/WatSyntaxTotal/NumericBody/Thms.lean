module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Readback

/-! # Numeric bodies: read-back

**Module read-back** (`numericFunctionsExports_canonicalReadback`). Every
`NumericFunctionsExports` module round-trips exactly through production `canonicalReadback?`:
* the canonical builder `moduleSyntax?`;
* the renderer `renderWatDocument?`;
* the full lexer `sexpWatFullExec? .core3`;
* `parseSupported?`.

The profile covers, alongside the numeric leaves, locals and direct calls, nested arbitrarily in
numeric `block`/`if`:
* float comparisons;
* `eqz`;
* float unary operators;
* integer unary operators that production names (`intUnName t op` defined);
* conversions.

Each added instruction is a production `Nullary` leaf. The canonical builder prints it as one
keyword, and the production sequence parser reads that keyword back as exactly the instruction,
whatever follows (`NumericBody.Readback`, through the shared `nullary_prefix`). The module
composition is the one `CallGlobal` uses.

`select` is excluded from this profile (see `SelectParse` for the parser's untyped `select`
arm). Indices, operand stacks and result types are not checked: this is text read-back, not
validation. No existing shared file is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- **Executable round trip** of every `NumericFunctionsExports` module. -/
theorem numericFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : NumericFunctionsExports m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericFunctionsExports_canonicalReadback h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
