module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Readback

/-! # Read-back of defined numeric globals

* **production inverse** (`numConstGlobal_inverse`): `globalSyntax?` and `Wat.parseGlobal?` on a
  defined `i32`, `i64`, `f32` or `f64` global, either mutability, with one constant initializer
  of its type, for every bit pattern. The integer constants are new for `i64`
  (`i64Const_inverse`); `i32` is #8394's and the float constants are the float lane's
  `f32Const_roundTrip`/`f64Const_roundTrip`.
* **composition** with #8388's types and mixed imports through #8394's `globals_inverse_append`:
  the executable text round trip (`numericTypeImportsNumGlobals_text_roundtrip`,
  `numericTypeImportsNumGlobals_canonicalReadback`).
* **inclusion**: `I32ConstGlobal` globals and #8394's `NumericTypeImportsGlobals` modules are
  instances. The later subprofiles that fix `I32ConstGlobal` are unchanged.

These are read-back statements on this subprofile only, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- The canonical `i64.const` initializer is read back exactly, for every bit pattern. -/
theorem i64Const_inverse (b : BitVec IntType.i64.width) :
    instructionTree? (.intConst .i64 b) = some [K "i64.const", K (toString b.toNat)] ∧
      Wat.parseInstructions? [K "i64.const", K (toString b.toNat)] = some [.intConst .i64 b] :=
  ⟨Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i64Const_tree b,
    Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i64Const_parse b⟩

/-- **Standalone production inverse** of a defined numeric global. -/
theorem numConstGlobal_inverse {g : Global} (h : NumConstGlobal g) : GlobalInverse g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numConstGlobal_inverse h

/-- The renderer's global-initializer condition holds. -/
theorem numConstGlobal_ok {g : Global} (h : NumConstGlobal g) : GlobalOK g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numConstGlobal_ok h

theorem i32ConstGlobal_numConst {g : Global} (h : I32ConstGlobal g) : NumConstGlobal g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstGlobal_numConst h

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsNumGlobals_syntax_readback {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, NumericImportOK ds.length im) (hg : ∀ g ∈ gs, NumConstGlobal g) :
    ∃ x, moduleSyntax? (typeImportsGlobalsModule ds ims gs) = some x ∧
      Wat.parseSupported? x = some (typeImportsGlobalsModule ds ims gs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsNumGlobals_syntax_readback hd hi hg

theorem numericTypeImportsNumGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsNumGlobals :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsNumGlobals_parserComplete

/-- `NumericTypeImportsNumGlobals` modules are in the renderer profile. -/
theorem numericTypeImportsNumGlobals_profile {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsNumGlobals_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeImportsNumGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsNumGlobals_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeImportsNumGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsNumGlobals_canonicalReadback h

/-- #8394's `i32` subprofile is included. -/
theorem numericTypeImportsNumGlobals_of_globals {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : NumericTypeImportsNumGlobals m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsNumGlobals_of_globals h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
