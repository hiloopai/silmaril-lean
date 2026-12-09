module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Readback

@[expose] public section

/-! # Read-back of modules ending in exports

The dispatch runs from the export suffix back through the earlier field groups:
`exports_inverse_append` (#8413) over the empty tail, then `funcs_inverse_append` (#8409), the
globals, memories and imports steps, and the type step. It is stated once, parameterized by the
import and export inverse capabilities (`exportsModule_syntax_readback_of_inverses`); this file's
dispatch and `ExportName`'s are instances of it. The text round trip goes through the
production document text bridge, `renderModule_exec_total` and `canonicalReadback?_eq`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export} {x : TypeIdx} (h : x.toNat < ds.length) :
    FuncTypeAt (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse_exports {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {im : Import}
    (h : NumericImportOK ds.length im) :
    ImportInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsMemoriesGlobalsFuncsExportsModule_syntax_of {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export} {xs ys ws zs us vs : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))) =
        some ys)
    (hw : ms.mapM memorySyntax? = some ws) (hg : gs.mapM globalSyntax? = some zs)
    (hf : fs.mapM (functionSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))) =
        some us)
    (he : es.mapM exportSyntax? = some vs) :
    moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
      some (doc [L (K "module" :: (xs ++ ys ++ ws ++ zs ++ us ++ vs))]) := by
  have hc :
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)).Ok :=
    (anon_moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).types =
    (numericTypesModule ds).types := rfl
  have him : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).imports = ims :=
    rfl
  have hme : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).memories = ms :=
    rfl
  have hgl : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).globals = gs :=
    rfl
  have hfn : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).funcs = fs := rfl
  have hex : (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).exports = es :=
    rfl
  rw [ht, him, hme, hgl, hfn, hex, hs, hi, hw, hg, hf, he]
  simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
    typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
    numericTypesModule]

/-- **The shared dispatch**, parameterized by import and export inverse capabilities. -/
theorem exportsModule_syntax_readback_of_inverses {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, ImportInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, ExportInverse e) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) := by
  obtain ⟨vs, hvs, hpvs⟩ := exports_inverse_append he
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨us, hus, hpus⟩ := funcs_inverse_append hf hpvs
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => i32ConstGlobal_inverse (hg g hmem)) hpus
  obtain ⟨ws, hws, hpws⟩ := memories_inverse_append
    (fun mt hmem => i32Memory_inverse (hm mt hmem)) hpzs
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append hi hpws
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hsyn := typeImportsMemoriesGlobalsFuncsExportsModule_syntax_of hxs hys hws hzs hus hvs
  refine ⟨_, hsyn, parseSupported_of_canonical (parseModule_fields ?_) hsyn⟩
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    ← List.append_nil vs, hpxs]
  simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
    typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
    numericTypesModule]

/-- **Production dispatch and syntax-tree read-back**, from the export suffix back through the
earlier field groups, under `FuncInverse` for each function in the module's own context. -/
theorem typeImportsMemoriesGlobalsFuncsExportsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) :=
  exportsModule_syntax_readback_of_inverses hd
    (fun im hmem => numericImport_inverse_exports (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) (hi im hmem))
    hm hg hf (fun e hmem => export_inverse (he e hmem).1 (he e hmem).2)

theorem typeImportsMemoriesGlobalsFuncsExports_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncsExports := by
  rintro m x ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl, hf⟩ hx
  obtain ⟨y, hy, hp⟩ := typeImportsMemoriesGlobalsFuncsExportsModule_syntax_readback hd hi hm hg
    (fun f hmem => (hf f hmem).2) he
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem typeImportsMemoriesGlobalsFuncsExports_profile {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : WatProfile m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, -, hg, he, rfl, hf⟩ := h
  have hp := numericTypeImportsGlobals_profile ⟨ds, ims, gs, hd, hi, hg, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsMemoriesGlobalsFuncsExportsModule,
      typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule], hp.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    fun f hmem => (hf f hmem).1,
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    fun e hmem => (he e hmem).1⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf', hk⟩ := hi _ him
  refine ⟨hn, hf', ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

/-- Each executable stage named, through the production document text bridge: canonical tree,
rendered WAT text, exact lexical read-back of the tree, and the supported parser returning the
source module. -/
theorem typeImportsMemoriesGlobalsFuncsExports_text_roundtrip {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (typeImportsMemoriesGlobalsFuncsExports_profile h)
  obtain ⟨m', hp⟩ := typeImportsMemoriesGlobalsFuncsExports_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem typeImportsMemoriesGlobalsFuncsExports_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := typeImportsMemoriesGlobalsFuncsExports_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8409's subprofile is the case with no exports. -/
theorem typeImportsMemoriesGlobalsFuncsExports_of_funcs {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : TypeImportsMemoriesGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, hd, hi, hm, hg, rfl, hf⟩ := h
  exact ⟨ds, ims, ms, gs, fs, [], hd, hi, hm, hg, by simp, rfl, hf⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
