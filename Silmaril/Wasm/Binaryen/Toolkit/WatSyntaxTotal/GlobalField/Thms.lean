module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Readback

/-! # Read-back of defined `i32` globals

* **production inverse** (`i32ConstGlobal_inverse`): `globalSyntax?` and `Wat.parseGlobal?` on a
  defined `i32` or `(mut i32)` global with a single `i32.const` initializer, for every 32-bit
  pattern. No other initializer is covered.
* **generic globals-list step** (`globals_inverse_append`): any globals satisfying
  `GlobalInverse`, in order, over any already-parsed tail. It is independent of the preceding
  fields, so later field kinds can compose with it.
* **composition** with #8388's types and mixed imports: dispatch
  (`typeImportsGlobalsModule_syntax_readback`) and the executable text round trip
  (`numericTypeImportsGlobals_text_roundtrip`, `numericTypeImportsGlobals_canonicalReadback`).

These are read-back statements on this subprofile only, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- The canonical `i32.const` initializer is read back exactly, for every bit pattern. -/
theorem i32Const_inverse (b : BitVec IntType.i32.width) :
    instructionTree? (.intConst .i32 b) = some [K "i32.const", K (toString b.toNat)] ∧
      Wat.parseInstructions? [K "i32.const", K (toString b.toNat)] = some [.intConst .i32 b] :=
  ⟨Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32Const_tree b,
    Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32Const_parse b⟩

/-- **Standalone production inverse** of a defined `i32` global. -/
theorem i32ConstGlobal_inverse {g : Global} (h : I32ConstGlobal g) : GlobalInverse g :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstGlobal_inverse h

/-- One `parseFields?` dispatcher step on a `global` field. -/
theorem parseFields_cons_global {y : Text.SExp} {ys : List Text.SExp} {g : Global}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "global") :: zs))
    (hg : Wat.parseGlobal? y = some g) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with globals := g :: m.globals } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_global hy hg hm

/-- **Generic globals-list step.** Globals whose production inverse holds are dispatched in
order over any tail `parseFields?` has already read. -/
theorem globals_inverse_append {gs : List Global} (h : ∀ g ∈ gs, GlobalInverse g)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : Wat.parseFields? rest = some m) :
    ∃ zs, gs.mapM globalSyntax? = some zs ∧
      Wat.parseFields? (zs ++ rest) = some { m with globals := gs ++ m.globals } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globals_inverse_append h hm

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsGlobalsModule_syntax_readback {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, NumericImportOK ds.length im) (hg : ∀ g ∈ gs, I32ConstGlobal g) :
    ∃ xs ys zs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      ims.mapM (importSyntax? (moduleContextAll (typeImportsGlobalsModule ds ims gs))) =
        some ys ∧
      gs.mapM globalSyntax? = some zs ∧
      moduleSyntax? (typeImportsGlobalsModule ds ims gs) =
        some (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys ++ zs))]) ∧
      Wat.parseSupported? (Formats.SExpEncoding.doc [L (K "module" :: (xs ++ ys ++ zs))]) =
        some (typeImportsGlobalsModule ds ims gs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsGlobalsModule_syntax_readback hd hi hg

theorem numericTypeImportsGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsGlobals :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsGlobals_parserComplete

/-- `NumericTypeImportsGlobals` modules are in the renderer profile. -/
theorem numericTypeImportsGlobals_profile {m : Wasm.Module} (h : NumericTypeImportsGlobals m) :
    WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsGlobals_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeImportsGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsGlobals_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeImportsGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsGlobals_canonicalReadback h

/-- #8388's subprofile is the case with no defined globals. -/
theorem numericTypeImportsGlobals_of_mixedImports {m : Wasm.Module}
    (h : NumericTypeMixedImports m) : NumericTypeImportsGlobals m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsGlobals_of_mixedImports h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
