module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Readback

/-! # Defined `i64.const` functions: module text read-back

* **production inverse** (`i64ConstFunction_funcInverse`, `i64ConstFunction_funcOK`): for every
  64-bit pattern, from #8592's `i64.const` instruction inverse and the float lane's generic
  one-leaf function inverse.
* **module read-back**: `NumFunctionsExports` (i32/i64/f32/f64 constant functions, numeric
  globals, exports) is included in #8595's `ReadbackGlobalsFuncsExports` and inherits its executable
  text round trip; no dispatch is restated.
* **inclusion**: #8595's `NumConstFunctionsExports` is contained; older profiles and their
  theorems are unchanged.

Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- The canonical `i64.const` instruction syntax, for every bit pattern. -/
theorem i64Const_syntax (b : BitVec IntType.i64.width) :
    instructionSyntax? (.intConst .i64 b) = some [K "i64.const", K (toString b.toNat)] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i64Const_syntax b

/-- **Function production inverse** of an `i64.const` function, in the module's own context. -/
theorem i64ConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I64ConstFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i64ConstFunction_funcInverse h

theorem i64ConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I64ConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i64ConstFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem numFunctionsExports_member {m : Wasm.Module} (h : NumFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numFunctionsExports_member h

/-- #8595's instance is included. -/
theorem numFunctionsExports_of_numConst {m : Wasm.Module} (h : NumConstFunctionsExports m) :
    NumFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numFunctionsExports_of_numConst h

/-- **Executable round trip with every stage named.** -/
theorem numFunctionsExports_text_roundtrip {m : Wasm.Module} (h : NumFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (numFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem numFunctionsExports_canonicalReadback {m : Wasm.Module} (h : NumFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (numFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
