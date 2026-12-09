module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Readback

@[expose] public section

/-! # Read-back of numeric types followed by function and global imports

* `globalType_inverse`: `globalTypeSyntax?` and `parseGlobalType?` on a numeric global type of
  either mutability;
* `globalImport_inverse`: `importSyntax?` and `parseImport?` on a numeric global import;
* `ImportInverse` and `imports_inverse_append`: a generic, kind-agnostic import-list step. Any
  import whose production inverse holds can be dispatched over any already-parsed tail, so
  further import kinds compose by proving `ImportInverse` alone;
* the module wrapper, profile inclusion and text round trip, reusing #8378's type step and
  canonical wrappers and `renderModule_exec_total`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem globalType_inverse {g : GlobalType} (h : NumVal g.value) :
    ∃ y, globalTypeSyntax? g = some y ∧ parseGlobalType? y = some g := by
  obtain ⟨mu, t⟩ := g
  cases mu <;> cases h <;>
    simp [globalTypeSyntax?, valueSyntax?, parseGlobalType?, parseValue?, toList?]

theorem globalImport_inverse {I : Text.Core.IdCtx} {a b : String} {g : GlobalType}
    (hn : NameOK a) (hf : NameOK b) (hg : NumVal g.value) :
    ImportInverse I ⟨a, b, .global g⟩ := by
  obtain ⟨ba, ha, hpa⟩ := name_inverse hn
  obtain ⟨bb, hb, hpb⟩ := name_inverse hf
  obtain ⟨y, hy, hpy⟩ := globalType_inverse hg
  refine ⟨L [K "import", .atom (.str ba), .atom (.str bb), L [K "global", y]], ?_, ?_,
    ⟨_, toList?_listOf _⟩⟩
  · simp only [importSyntax?, ha, hb, hy]
    rfl
  · simp only [parseImport?, toList?_listOf, hpa, hpb, hpy, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem funcImport_inverse' {I : Text.Core.IdCtx} {a b : String} {x : TypeIdx}
    (hn : NameOK a) (hf : NameOK b) (ht : ∃ ft, functionType? I x = some ft) :
    ImportInverse I ⟨a, b, .func x⟩ :=
  funcImport_inverse (i := (a, b, x)) hn hf ht

/-- **Generic import-list step.** Imports whose production inverse holds are dispatched in
order over any tail the dispatcher has already read. -/
theorem imports_inverse_append {I : Text.Core.IdCtx} {ims : List Import}
    (h : ∀ im ∈ ims, ImportInverse I im) {rest : List Text.SExp} {m : Wasm.Module}
    (hm : parseFields? rest = some m) :
    ∃ ys, ims.mapM (importSyntax? I) = some ys ∧
      parseFields? (ys ++ rest) = some { m with imports := ims ++ m.imports } := by
  induction ims with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons im ims ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h im (by simp)
    obtain ⟨ys, hys, hpys⟩ := ih (fun im hi => h im (by simp [hi]))
    refine ⟨y :: ys, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hys]
    · rw [List.cons_append, parseFields?_cons_import hhead hpy hpys]
      simp

theorem typeImportsModule_funcTypeAt {ds : List NumericDecl} {ims : List Import}
    {x : TypeIdx} (h : x.toNat < ds.length) : FuncTypeAt (typeImportsModule ds ims) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse {ds : List NumericDecl} {ims : List Import} {im : Import}
    (h : NumericImportOK ds.length im) :
    ImportInverse (moduleContextAll (typeImportsModule ds ims)) im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsModule_syntax_of {ds : List NumericDecl} {ims : List Import}
    {xs ys : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax? (moduleContextAll (typeImportsModule ds ims))) = some ys) :
    moduleSyntax? (typeImportsModule ds ims) = some (doc [L (K "module" :: (xs ++ ys))]) := by
  have hc : (moduleContextAll (typeImportsModule ds ims)).Ok :=
    (anon_moduleContextAll (typeImportsModule ds ims)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsModule ds ims).types = (numericTypesModule ds).types := rfl
  have him : (typeImportsModule ds ims).imports = ims := rfl
  rw [ht, him, hs, hi]
  simp [typeImportsModule, numericTypesModule]

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsModule_syntax_readback {ds : List NumericDecl} {ims : List Import}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im) :
    ∃ xs ys, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      ims.mapM (importSyntax? (moduleContextAll (typeImportsModule ds ims))) = some ys ∧
      moduleSyntax? (typeImportsModule ds ims) = some (doc [L (K "module" :: (xs ++ ys))]) ∧
      parseSupported? (doc [L (K "module" :: (xs ++ ys))]) =
        some (typeImportsModule ds ims) := by
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse (ims := ims) (hi im hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hm := typeImportsModule_syntax_of hxs hys
  refine ⟨xs, ys, hxs, hys, hm, parseSupported_of_canonical (parseModule_fields ?_) hm⟩
  rw [← List.append_nil ys, hpxs]
  simp [typeImportsModule, numericTypesModule]

theorem numericTypeMixedImports_parserComplete :
    CanonicalTreeParserComplete NumericTypeMixedImports := by
  rintro m x ⟨ds, ims, hd, hi, rfl⟩ hx
  obtain ⟨xs, ys, -, -, hm, hp⟩ := typeImportsModule_syntax_readback hd hi
  rw [hx] at hm
  cases hm
  exact ⟨_, hp⟩

theorem numericTypeMixedImports_profile {m : Wasm.Module} (h : NumericTypeMixedImports m) :
    WatProfile m := by
  obtain ⟨ds, ims, hd, hi, rfl⟩ := h
  refine ⟨?_, ?_, by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule],
    by simp [typeImportsModule, numericTypesModule]⟩
  · intro rt hrt
    have hrt' : rt ∈ (numericTypesModule ds).types := hrt
    exact (numericTypeList_profile ⟨ds, hd, rfl⟩).1 rt hrt'
  · intro im him
    obtain ⟨a, b, ty⟩ := im
    obtain ⟨hn, hf, hk⟩ := hi _ him
    refine ⟨hn, hf, ?_⟩
    cases ty with
    | func x => exact typeImportsModule_funcTypeAt hk
    | global _ => trivial
    | tag _ => exact hk.elim
    | memory _ => exact hk.elim
    | table _ => exact hk.elim

/-- Each executable stage named: canonical tree, rendered WAT text, exact lexical read-back of
the tree, and the supported parser returning the source module. -/
theorem numericTypeMixedImports_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeMixedImports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (numericTypeMixedImports_profile h)
  obtain ⟨m', hp⟩ := numericTypeMixedImports_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeMixedImports_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeMixedImports m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeMixedImports_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8383's subprofile is the case with function imports only. -/
theorem numericTypeMixedImports_of_typeImports {m : Wasm.Module} (h : NumericTypeImports m) :
    NumericTypeMixedImports m := by
  obtain ⟨ds, is, hd, hi, rfl⟩ := h
  refine ⟨ds, is.map FuncImportDecl.toImport, hd, ?_, rfl⟩
  intro im him
  obtain ⟨i, hmem, rfl⟩ := List.mem_map.mp him
  obtain ⟨hn, hf, hx⟩ := hi i hmem
  exact ⟨hn, hf, hx⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
