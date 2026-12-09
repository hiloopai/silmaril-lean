module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Readback

/-! # Function-list dispatch and composition under a parametric `FuncInverse`

* **dispatcher step** (`parseFields_cons_function`) and **generic functions-list step**
  (`funcs_inverse_append`) for any functions satisfying `FuncInverse I`;
* **composition** after #8403's types, imports, memories and globals, in `moduleSyntax?` field
  order: dispatch (`typeImportsMemoriesGlobalsFuncsModule_syntax_readback`) under explicit
  `FuncInverse` premises, and parser completeness, profile inclusion and the executable text
  round trip on `TypeImportsMemoriesGlobalsFuncs`, whose function conditions (`FuncOK`,
  `FuncInverse`) are explicit membership conditions.

No single-field function inverse is proved or assumed here. A later proof of `FuncInverse` for a
function domain instantiates these theorems; a concrete function-bearing witness waits for it.
These are read-back statements, not general Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- One `parseFields?` dispatcher step on a `func` field. -/
theorem parseFields_cons_function {y : Text.SExp} {ys : List Text.SExp} {f : Func}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "func") :: zs))
    (hf : Wat.parseFunction? y = some f) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with funcs := f :: m.funcs } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_function hy hf hm

/-- **Generic functions-list step.** Functions whose production inverse holds in `I` are
dispatched in order over any tail `parseFields?` has already read. -/
theorem funcs_inverse_append {I : Text.Core.IdCtx} {fs : List Func}
    (h : ∀ f ∈ fs, FuncInverse I f) {rest : List Text.SExp} {m : Wasm.Module}
    (hm : Wat.parseFields? rest = some m) :
    ∃ us, fs.mapM (functionSyntax? I) = some us ∧
      Wat.parseFields? (us ++ rest) = some { m with funcs := fs ++ m.funcs } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.funcs_inverse_append h hm

/-- **Production dispatch and syntax-tree read-back**, given `FuncInverse` for each function in
the module's own context. -/
theorem typeImportsMemoriesGlobalsFuncsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs)) f) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) = some x ∧
      Wat.parseSupported? x = some (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncsModule_syntax_readback
    hd hi hm hg hf

theorem typeImportsMemoriesGlobalsFuncs_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncs :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncs_parserComplete

/-- `TypeImportsMemoriesGlobalsFuncs` modules are in the renderer profile. -/
theorem typeImportsMemoriesGlobalsFuncs_profile {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncs_profile h

/-- **Executable round trip with every stage named.** -/
theorem typeImportsMemoriesGlobalsFuncs_text_roundtrip {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncs_text_roundtrip h

/-- **Executable round trip.** -/
theorem typeImportsMemoriesGlobalsFuncs_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncs_canonicalReadback h

/-- #8403's subprofile is the case with no functions. -/
theorem typeImportsMemoriesGlobalsFuncs_of_memoriesGlobals {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : TypeImportsMemoriesGlobalsFuncs m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsFuncs_of_memoriesGlobals
    h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
