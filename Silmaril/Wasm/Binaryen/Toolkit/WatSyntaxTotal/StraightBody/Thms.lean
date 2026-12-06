module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Readback

/-! # Straight-line function bodies: read-back

* **reusable body composition** (`body_parse`): a body whose instructions satisfy
  `PrefixInverse` is read back by `parseInstructions?` from its flattened canonical tokens.
  `straightFunction_inverse` is the resulting `FuncInverse` for a parameterless function with no
  locals.
* **numeric instances** (`numStraightInstr_prefix`): every `i32`/`i64`/`f32`/`f64` constant and
  every `intBinOp`/`floatBinOp`, both widths. The operators go through one symbolic nullary-keyword
  step and the production keyword decoder's inverse (`NullaryDecode.decode_of_nullaryName`).
* **module read-back**: `StraightFunctionsExports` is included in #8595's
  `ReadbackGlobalsFuncsExports` (`straightFunctionsExports_member`) and inherits its executable
  text round trip; #8599's `NumFunctionsExports` is included in it.

Operand-stack and result types are not checked: text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- **Body read-back.** -/
theorem body_parse {is : List Instr} (h : ∀ i ∈ is, PrefixInverse i) :
    ∃ parts, is.mapM instructionSyntax? = some parts ∧
      Wat.parseInstructions? parts.flatten = some is :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.body_parse h

/-- **Function inverse** of a parameterless function with a straight-line body. -/
theorem straightFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {is : List Instr}
    (h : ∀ i ∈ is, PrefixInverse i)
    (hft : ∃ ft, functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    FuncInverse I ⟨type, [], is⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.straightFunction_inverse h hft

/-- Every numeric constant and binary operator is a `PrefixInverse` instruction. -/
theorem numStraightInstr_prefix {i : Instr} (h : NumStraightInstr i) : PrefixInverse i :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numStraightInstr_prefix h

theorem straightFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : StraightFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.straightFunction_funcInverse h

theorem straightFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : StraightFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.straightFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem straightFunctionsExports_member {m : Wasm.Module} (h : StraightFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.straightFunctionsExports_member h

/-- #8599's profile is included. -/
theorem straightFunctionsExports_of_numFunctions {m : Wasm.Module}
    (h : NumFunctionsExports m) : StraightFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.straightFunctionsExports_of_numFunctions h

/-- **Executable round trip with every stage named.** -/
theorem straightFunctionsExports_text_roundtrip {m : Wasm.Module}
    (h : StraightFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (straightFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem straightFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : StraightFunctionsExports m) : canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (straightFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
