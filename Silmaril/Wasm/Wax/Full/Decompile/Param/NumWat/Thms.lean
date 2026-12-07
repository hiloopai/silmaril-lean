module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumWat

/-! # Exported constant modules through canonical Core WAT

For every exported constant module `constModule vt c` (`Num`) with a numeric result type and a
constant body, the chain production `moduleSyntax?`, the production renderer
`renderWatDocument?`, the production lexer `sexpWatFullExec? .core3`, then the production parser
`parseSupported?` returns the module itself: **exact bits**, with no normalization.

* **Membership** (`constModule_straightFunctionsExports`): any `NumVal` result type and any
  `NumStraightInstr` body put the module in `StraightBody`'s `StraightFunctionsExports` profile.
  The module is that profile's `typeImportsMemoriesGlobalsFuncsExportsModule` by `rfl`. The
  read-back theorems are the profile's own.
* **Integer constants** (`intConstModule_*`, `constI64_canonicalReadback`,
  `constI32_canonicalReadback`): both widths and every bit pattern, including the signed minimum,
  through #8592's integer-constant inverse.
* **Float constants** (`floatConstModule_*`, `constF32_canonicalReadback`,
  `constF64_canonicalReadback`): both widths and **every** bit pattern, with exact bit equality.
  This covers positive and negative zero, subnormals, infinities, and NaN with either sign and any
  payload, signalling or quiet. The renderer prints the canonical `Wat.Print.f32Bits` /
  `f64Bits` spelling. The production parser's float step reads it back as exactly the same bits
  (`FloatParse`'s `f32Const_roundTrip` / `f64Const_roundTrip`, for every `bits`), and the module
  round trip includes the lexer. No float value is restricted or normalized.

This is text read-back of canonical Core WAT, not Wasm validation. It says nothing about Wax
source, decompilation, lowering, resolution or bytes, and assumes nothing about them.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding.Wat

/-- Any exported constant module with a numeric result type and a `NumStraightInstr` body is in
the `StraightFunctionsExports` read-back profile. -/
theorem constModule_straightFunctionsExports (vt : Silmaril.Wasm.ValType) (c : Silmaril.Wasm.Instr)
    (hv : NumVal vt)
    (hc : NumStraightInstr c) : StraightFunctionsExports (constModule vt c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumWat.constModule_member vt c hv hc

/-- **Canonical Core WAT read-back** of any such exported constant module. -/
theorem constModule_canonicalReadback (vt : Silmaril.Wasm.ValType) (c : Silmaril.Wasm.Instr)
    (hv : NumVal vt)
    (hc : NumStraightInstr c) : canonicalReadback? (constModule vt c) = some (constModule vt c) :=
  straightFunctionsExports_canonicalReadback (constModule_straightFunctionsExports vt c hv hc)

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

/-- The exported float-constant module is in the `StraightFunctionsExports` read-back profile,
for both widths and every bit pattern. -/
theorem floatConstModule_straightFunctionsExports (t : FloatType) (b : BitVec t.width) :
    StraightFunctionsExports (constModule (.num (.float t)) (.floatConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumWat.floatConstModule_member t b

/-- **Every stage named**, float constants: production syntax, render, lex and parse return the
module with exactly the same bits. -/
theorem floatConstModule_text_roundtrip (t : FloatType) (b : BitVec t.width) :
    ∃ x text, moduleSyntax? (constModule (.num (.float t)) (.floatConst t b)) = some x ∧
      renderWatDocument? x = some text ∧ sexpWatFullExec? .core3 text = some x ∧
      parseSupported? x = some (constModule (.num (.float t)) (.floatConst t b)) :=
  straightFunctionsExports_text_roundtrip (floatConstModule_straightFunctionsExports t b)

/-- **Canonical Core WAT read-back** of the exported float-constant module, exact bits. -/
theorem floatConstModule_canonicalReadback (t : FloatType) (b : BitVec t.width) :
    canonicalReadback? (constModule (.num (.float t)) (.floatConst t b)) =
      some (constModule (.num (.float t)) (.floatConst t b)) :=
  straightFunctionsExports_canonicalReadback (floatConstModule_straightFunctionsExports t b)

/-- **The `f32` singleton template**, for every `b : BitVec 32`: signed zeros, subnormals,
infinities and every NaN sign and payload, with exact bits. -/
theorem constF32_canonicalReadback (b : BitVec 32) :
    canonicalReadback? (constF32 b) = some (constF32 b) :=
  floatConstModule_canonicalReadback .f32 b

/-- **The `f64` singleton template**, for every `b : BitVec 64`, with exact bits. -/
theorem constF64_canonicalReadback (b : BitVec 64) :
    canonicalReadback? (constF64 b) = some (constF64 b) :=
  floatConstModule_canonicalReadback .f64 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
