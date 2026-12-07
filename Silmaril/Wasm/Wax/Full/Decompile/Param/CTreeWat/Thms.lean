module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.CoreReadback.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWat

/-! # Constant-tree modules through canonical Core WAT

For both integer types `t` and **every** constant tree `c : CTree t` (any shape and depth, any
parameter leaves, any constant `b : BitVec t.width`, all fifteen integer binary operators),
`treeMod t c.code` round-trips exactly through canonical Core WAT. The chain is production
`moduleSyntax?`, the production renderer `renderWatDocument?`, the production lexer
`sexpWatFullExec? .core3`, then the production parser `parseSupported?`.

* **Membership** (`ctreeMod_localFunctionsExports`): the module is in `LocalBody`'s
  `LocalFunctionsExports`.
  - The instruction facts are read off the tree's own code: `local.get k`, `t.const b` and the
    integer binary operators are all `LocalStraightInstr`.
  - The module shape is the operator-tree lane's shared `treeMod_member_of`, not restated.
* **Read-back** (`ctreeMod_text_roundtrip`, `ctreeMod_canonicalReadback`): the profile's own
  theorems, applied.
* **Composed with the production round trip** (`pipeline_ctreeMod_canonicalReadback_of`): under
  **exactly** the existing open premises `Task.parseCTree t c` and `Task.lowerCTree t c`,
  `RoundTrip.pipeline` returns `treeMod t c.code` (`pipeline_ctreeMod_of`), and that successful
  output reads back through canonical Core WAT (`CoreWat.pipeline_canonicalReadback`). The
  pipeline half is only as strong as those premises.

**Bounds.** None. The profile constrains only the declared type (`([t, t], [t])`, numeric) and
the function's locals (none). It places no bound on the body's length or the tree's depth, and
the constant-instruction inverse covers every bit pattern. `OpTree` is the constant-free special
case: `treeMod_canonicalReadback`, through `code_toC`.

This is text read-back of canonical Core WAT, not Wasm validation. Local indices are below 2 by
construction, but the profile does not check them. It says nothing about Wax source,
decompilation, lowering, elaboration or bytes, and assumes nothing about them.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding.Wat

/-- Every constant-tree module is in `LocalBody`'s profile. -/
theorem ctreeMod_localFunctionsExports (t : IntType) (c : CTree t) :
    LocalFunctionsExports (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWat.ctreeMod_member t c

/-- **Every stage named**: production syntax, render, lex and parse return the module. -/
theorem ctreeMod_text_roundtrip (t : IntType) (c : CTree t) :
    ∃ x text, moduleSyntax? (treeMod t c.code) = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ parseSupported? x = some (treeMod t c.code) :=
  localFunctionsExports_text_roundtrip (ctreeMod_localFunctionsExports t c)

/-- **Canonical Core WAT read-back** of every constant-tree module. -/
theorem ctreeMod_canonicalReadback (t : IntType) (c : CTree t) :
    canonicalReadback? (treeMod t c.code) = some (treeMod t c.code) :=
  localFunctionsExports_canonicalReadback (ctreeMod_localFunctionsExports t c)

/-- **Composed with the production round trip**, under exactly `Task.parseCTree t c` and
`Task.lowerCTree t c`: the pipeline returns the module, and that output reads back through
canonical Core WAT. -/
theorem pipeline_ctreeMod_canonicalReadback_of (t : IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) ∧
      canonicalReadback? (treeMod t c.code) = some (treeMod t c.code) :=
  ⟨pipeline_ctreeMod_of t c hP hL,
    CoreWat.pipeline_canonicalReadback (pipeline_ctreeMod_of t c hP hL)
      (localFunctionsExports_member (ctreeMod_localFunctionsExports t c))⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
