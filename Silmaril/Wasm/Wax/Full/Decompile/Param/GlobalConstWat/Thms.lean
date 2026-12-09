module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstWat

/-! # The immutable `i32` constant-global module through canonical Core WAT

For every `b : BitVec 32`, `gConstI32 b` (`GlobalConst`, #8919) round-trips exactly through
canonical Core WAT. The chain is production `moduleSyntax?`, the production renderer
`renderWatDocument?`, the production lexer `sexpWatFullExec? .core3`, then the production parser
`parseSupported?`. The module is:
* one final function type `() → i32`;
* one immutable `i32` global initialized to `i32.const b`;
* one function of that type whose body is `global.get 0`;
* the export `"run"`.

* **Membership** (`gConstI32_callFunctionsExports`): the module is in `CallGlobal`'s
  `CallFunctionsExports` profile (#8618), for every `b`. The global is a `NumConstGlobal`, covered
  by #8592's `i32ConstGlobal_inverse` for every bit pattern. The body is a `CallInstr`, whose
  `global.get` read-back is the bounded `callInstr_bounded`. The module is that profile's
  `typeImportsMemoriesGlobalsFuncsExportsModule` by `rfl`, so no normalization is needed.
* **Read-back** (`gConstI32_text_roundtrip`, `gConstI32_canonicalReadback`): the profile's
  existing theorems, applied.

This is text read-back of canonical Core WAT, not Wasm validation. It says nothing about Wax
source, decompilation, lowering, resolution or bytes, and assumes nothing about them.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding.Wat

/-- The constant-global module is in the `CallFunctionsExports` read-back profile. -/
theorem gConstI32_callFunctionsExports (b : BitVec 32) : CallFunctionsExports (gConstI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstWat.gConstI32_member b

/-- **Every stage named**: production syntax, render, lex and parse return the module. -/
theorem gConstI32_text_roundtrip (b : BitVec 32) :
    ∃ x text, moduleSyntax? (gConstI32 b) = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ parseSupported? x = some (gConstI32 b) :=
  callFunctionsExports_text_roundtrip (gConstI32_callFunctionsExports b)

/-- **Canonical Core WAT read-back** of the constant-global module, for every `i32` constant. -/
theorem gConstI32_canonicalReadback (b : BitVec 32) :
    canonicalReadback? (gConstI32 b) = some (gConstI32 b) :=
  callFunctionsExports_canonicalReadback (gConstI32_callFunctionsExports b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
