module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumWat

/-! # Exported integer-constant modules through canonical Core WAT

For both integer types `t` and every `b : BitVec t.width`, the exported constant module
`constModule (.num (.int t)) (.intConst t b)` (`Num`) round-trips exactly through canonical Core
WAT. The chain is production `moduleSyntax?`, the production renderer `renderWatDocument?`, the
production lexer `sexpWatFullExec? .core3`, then the production parser `parseSupported?`.

* **Membership** (`intConstModule_straightFunctionsExports`): the module is in `StraightBody`'s
  `StraightFunctionsExports` profile. Its body `t.const b` is a `NumStraightInstr` for every
  bit pattern, whose read-back is #8592's integer-constant inverse. The module is that profile's
  `typeImportsMemoriesGlobalsFuncsExportsModule` by `rfl`, so no normalization is needed.
* **The family** (`intConstModule_text_roundtrip`, `intConstModule_canonicalReadback`): the
  profile's existing theorems, applied once for both widths.
* **The singleton templates:**
  - `constI64_canonicalReadback` (`i64.const b`, every `b : BitVec 64`, including the signed
    minimum `-2^63`);
  - `constI32_canonicalReadback` (`i32.const b`, through `constI32_eq`).

  Both are instances of the family: no width-specific proof.

This is text read-back of canonical Core WAT, not Wasm validation. It says nothing about Wax
source, decompilation, lowering, resolution or bytes, and assumes nothing about them.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding.Wat

/-- The exported integer-constant module is in the `StraightFunctionsExports` read-back
profile, for both widths and every bit pattern. -/
theorem intConstModule_straightFunctionsExports (t : IntType) (b : BitVec t.width) :
    StraightFunctionsExports (constModule (.num (.int t)) (.intConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumWat.intConstModule_member t b

/-- **Every stage named**: production syntax, render, lex and parse return the module. -/
theorem intConstModule_text_roundtrip (t : IntType) (b : BitVec t.width) :
    ∃ x text, moduleSyntax? (constModule (.num (.int t)) (.intConst t b)) = some x ∧
      renderWatDocument? x = some text ∧ sexpWatFullExec? .core3 text = some x ∧
      parseSupported? x = some (constModule (.num (.int t)) (.intConst t b)) :=
  straightFunctionsExports_text_roundtrip (intConstModule_straightFunctionsExports t b)

/-- **Canonical Core WAT read-back** of the exported integer-constant module. -/
theorem intConstModule_canonicalReadback (t : IntType) (b : BitVec t.width) :
    canonicalReadback? (constModule (.num (.int t)) (.intConst t b)) =
      some (constModule (.num (.int t)) (.intConst t b)) :=
  straightFunctionsExports_canonicalReadback (intConstModule_straightFunctionsExports t b)

/-- **The `i64` singleton template**, for every `b : BitVec 64`. -/
theorem constI64_canonicalReadback (b : BitVec 64) :
    canonicalReadback? (constI64 b) = some (constI64 b) :=
  intConstModule_canonicalReadback .i64 b

/-- **The `i32` singleton template**, for every `b : BitVec 32`. -/
theorem constI32_canonicalReadback (b : BitVec 32) :
    canonicalReadback? (constI32 b) = some (constI32 b) := by
  rw [constI32_eq]; exact intConstModule_canonicalReadback .i32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
