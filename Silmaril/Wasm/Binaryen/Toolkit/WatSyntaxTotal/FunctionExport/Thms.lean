module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Readback

/-! # Exported defined `i32.const` functions: discharged read-back

#8418's public `function_parser_inverse` discharges #8409/#8416's explicit `FuncInverse`
condition for `i32ConstFunction x b` in the composed module's own context, when `x` names a
parameterless declared numeric type (`i32ConstFunction_funcInverse`); `FuncOK` also holds
(`i32ConstFunction_funcOK`). Hence `I32ConstFunctionsExports` modules, with defined functions and
exports, round-trip through the production document text bridge with no function premise left
(`i32ConstFunctionsExports_text_roundtrip`, `i32ConstFunctionsExports_canonicalReadback`).

This is text read-back, not Wasm validation: export indices, function result types and bodies
are not type-checked.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- `FuncInverse` for a defined `i32.const` function in #8416's composed module, from #8418's
public `function_parser_inverse`. -/
theorem i32ConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I32ConstFunctionIn ds f) :
    FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstFunction_funcInverse h

theorem i32ConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I32ConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstFunction_funcOK h

/-- **Discharge.** Every function condition of #8416's subprofile is proved. -/
theorem i32ConstFunctionsExports_member {m : Wasm.Module} (h : I32ConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstFunctionsExports_member h

/-- **Executable round trip with every stage named**, through the production document text
bridge, with no function premise. -/
theorem i32ConstFunctionsExports_text_roundtrip {m : Wasm.Module}
    (h : I32ConstFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  typeImportsMemoriesGlobalsFuncsExports_text_roundtrip (i32ConstFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem i32ConstFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : I32ConstFunctionsExports m) : canonicalReadback? m = some m :=
  typeImportsMemoriesGlobalsFuncsExports_canonicalReadback (i32ConstFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
