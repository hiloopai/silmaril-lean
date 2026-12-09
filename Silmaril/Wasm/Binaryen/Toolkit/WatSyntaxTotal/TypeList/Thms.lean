module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Readback

/-! # Read-back of type-only modules with an ordered list of numeric function types

On `NumericTypeList`, an ordered and possibly empty list of standalone numeric function type
declarations:

* **dispatch** (`numericTypesModule_syntax_readback`): `moduleSyntax?` wraps the field trees that
  the type production builds, in order, and `Wat.parseSupported?` returns exactly the module
  from that tree;
* **text** (`numericTypeList_text_roundtrip`, `numericTypeList_canonicalReadback`): the existing
  renderer totality and executable lexer read-back (`renderModule_exec_total`) carry this to the
  rendered WAT text.

This covers only these type-only modules. It makes no claim about other fields or about
`WatProfile` as a whole; recursion groups with several members and subtyping are not admitted.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- One `parseFields?` dispatcher step on a `type` field. -/
theorem parseFields_cons_type {x : Text.SExp} {xs : List Text.SExp} {rt : RecType}
    {m : Wasm.Module} (ht : Wat.parseType? x = some rt) (hm : Wat.parseFields? xs = some m) :
    Wat.parseFields? (x :: xs) = some { m with types := rt :: m.types } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_type ht hm

/-- **Production dispatch and syntax-tree read-back.** -/
theorem numericTypesModule_syntax_readback {ds : List NumericDecl}
    (h : ∀ d ∈ ds, NumericDeclOK d) :
    ∃ xs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      moduleSyntax? (numericTypesModule ds) =
        some (Formats.SExpEncoding.doc [L (K "module" :: xs)]) ∧
      Wat.parseSupported? (Formats.SExpEncoding.doc [L (K "module" :: xs)]) =
        some (numericTypesModule ds) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypesModule_syntax_readback h

theorem numericTypeList_parserComplete : CanonicalTreeParserComplete NumericTypeList :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeList_parserComplete

/-- `NumericTypeList` modules are in the renderer profile. -/
theorem numericTypeList_profile {m : Wasm.Module} (h : NumericTypeList m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeList_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeList_text_roundtrip {m : Wasm.Module} (h : NumericTypeList m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeList_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeList_canonicalReadback {m : Wasm.Module} (h : NumericTypeList m) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeList_canonicalReadback h

/-- The single-declaration subprofile of #8373 is the one-element case. -/
theorem numericTypeList_of_typeOnly {m : Wasm.Module} (h : NumericTypeOnly m) :
    NumericTypeList m := by
  obtain ⟨ps, rs, hp, hr, hpl, hrl, rfl⟩ := h
  exact ⟨[(ps, rs)], by simpa using ⟨hp, hr, hpl, hrl⟩, rfl⟩

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
