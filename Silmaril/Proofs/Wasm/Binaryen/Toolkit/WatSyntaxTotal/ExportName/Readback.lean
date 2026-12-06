module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Readback

@[expose] public section

/-! # Read-back of modules ending in exports with arbitrary UTF-8 names

The tree parser already inverts every name. `nameSyntax?` succeeds on every `String`, because
its guard `Unicode.utf8? s.toUTF8… = some s` is `Unicode.utf8?_utf8 s`. `parseExport?` decodes
the atom with that same `Unicode.utf8?`. So `name_inverse_utf8` and `export_inverse_utf8` need
no condition on the name. `ExportModule`'s `NameOK` premise came from going through
`nameSyntax?_out`, not from the parser. The module dispatch is `ExportModule`'s with this export
step; the text read-back is `canonicalReadback_of_parserComplete_bytes`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- **Every name** is the string atom of its UTF-8 encoding, which decodes back to it. -/
theorem name_inverse_utf8 (s : String) :
    nameSyntax? s = some (.atom (.str s.toUTF8.data.toList)) ∧
      Unicode.utf8? s.toUTF8.data.toList = some s := by
  have hu : Unicode.utf8? s.toUTF8.data.toList = some s := Unicode.utf8?_utf8 s
  refine ⟨?_, hu⟩
  simp only [nameSyntax?]
  rw [ite_eq_left hu]

/-- **The export inverse for any name.** -/
theorem export_inverse_utf8 {e : Export} (hk : ExportKindOK e.index) : ExportInverse e := by
  obtain ⟨name, index⟩ := e
  obtain ⟨hb, hpb⟩ := name_inverse_utf8 name
  cases index with
  | func x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str name.toUTF8.data.toList),
      L [K "func", K (toString x.toNat)]], ?_, ?_, ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | memory x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str name.toUTF8.data.toList),
      L [K "memory", K (toString x.toNat)]], ?_, ?_, ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | global x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str name.toUTF8.data.toList),
      L [K "global", K (toString x.toNat)]], ?_, ?_, ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | tag _ => exact hk.elim
  | table _ => exact hk.elim

/-- **Production dispatch and syntax-tree read-back** with any export names. -/
theorem utf8ExportsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) := by
  obtain ⟨vs, hvs, hpvs⟩ := exports_inverse_append
    (fun e hmem => export_inverse_utf8 (he e hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨us, hus, hpus⟩ := funcs_inverse_append hf hpvs
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => i32ConstGlobal_inverse (hg g hmem)) hpus
  obtain ⟨ws, hws, hpws⟩ := memories_inverse_append
    (fun mt hmem => i32Memory_inverse (hm mt hmem)) hpzs
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_exports (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) (hi im hmem)) hpws
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hsyn := typeImportsMemoriesGlobalsFuncsExportsModule_syntax_of hxs hys hws hzs hus hvs
  refine ⟨_, hsyn, parseSupported_of_canonical (parseModule_fields ?_) hsyn⟩
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    ← List.append_nil vs, hpxs]
  simp [typeImportsMemoriesGlobalsFuncsExportsModule, typeImportsMemoriesGlobalsFuncsModule,
    typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
    numericTypesModule]

theorem utf8Exports_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncsUtf8Exports := by
  rintro m x ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl, hf⟩ hx
  obtain ⟨y, hy, hp⟩ := utf8ExportsModule_syntax_readback hd hi hm hg
    (fun f hmem => (hf f hmem).2) (fun e hmem => (he e hmem).2)
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem utf8Exports_profileBytes {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsUtf8Exports m) : WatProfileBytes m := by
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
  refine ⟨hn.2, hf'.2, ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsFuncsExportsModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem utf8Exports_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsUtf8Exports m) : canonicalReadback? m = some m :=
  canonicalReadback_of_parserComplete_bytes utf8Exports_parserComplete h
    (utf8Exports_profileBytes h)

/-- `ExportModule`'s subprofile is the case with `NameOK` export names. -/
theorem utf8Exports_of_exports {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) :
    TypeImportsMemoriesGlobalsFuncsUtf8Exports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, hmod, hf⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun e hmem => ⟨(he e hmem).1.2, (he e hmem).2⟩,
    hmod, hf⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
