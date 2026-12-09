module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Readback

@[expose] public section

/-! # Read-back of data segments

`i32ConstData_inverse` gives the S-expression inverse of a passive or `i32.const`-offset data
field for arbitrary bytes. Then come one `parseFields?` step on a `data` field and a generic
preserve-tail data step. They compose with `MemoryGlobal`'s globals, memories, imports and types
steps in `moduleSyntax?` field order. The text read-back adds `PrintableData` for every segment,
which is exactly the data part of `WatProfile`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem i32ConstData_inverse {d : Data} (h : I32ConstData d) : DataInverse d := by
  obtain ⟨⟨bytes⟩, mode⟩ := d
  rcases h with hm | ⟨mem, b, hm⟩
  · change mode = _ at hm
    subst hm
    refine ⟨L [K "data", .atom (.str bytes.toList)], rfl, ?_, ⟨_, toList?_listOf _⟩⟩
    simp only [parseData?, toList?_listOf, Option.bind_eq_bind, Option.bind_some]
    simp
  · change mode = _ at hm
    subst hm
    have ht : constantSyntax? [.intConst .i32 b] =
        some [K "i32.const", K (toString b.toNat)] := by
      simp only [constantSyntax?, List.mapM_cons, List.mapM_nil, i32Const_tree]
      rfl
    refine ⟨L [K "data", L [K "memory", K (toString mem.toNat)],
      L (K "offset" :: [K "i32.const", K (toString b.toNat)]), .atom (.str bytes.toList)],
      ?_, ?_, ⟨_, toList?_listOf _⟩⟩
    · simp only [dataSyntax?, (index_inverse mem).1, ht]
      rfl
    · simp only [parseData?, toList?_listOf, Option.bind_eq_bind, Option.bind_some,
        (index_inverse mem).2, i32Const_parse, Option.pure_def]

/-- One `parseFields?` step on a `data` field. -/
theorem parseFields?_cons_data {y : Text.SExp} {ys : List Text.SExp} {d : Data}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "data") :: zs))
    (hd : parseData? y = some d) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with data := d :: m.data } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [hd]
  rfl

/-- **Generic data-list step** over any already-parsed tail. -/
theorem data_inverse_append {dss : List Data} (h : ∀ d ∈ dss, DataInverse d)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : parseFields? rest = some m) :
    ∃ vs, dss.mapM dataSyntax? = some vs ∧
      parseFields? (vs ++ rest) = some { m with data := dss ++ m.data } := by
  induction dss with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons d dss ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h d (by simp)
    obtain ⟨vs, hvs, hpvs⟩ := ih (fun d hd => h d (by simp [hd]))
    refine ⟨y :: vs, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hvs]
    · rw [List.cons_append, parseFields?_cons_data hhead hpy hpvs]
      simp

theorem typeImportsMemoriesGlobalsDataModule_funcTypeAt {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {dss : List Data}
    {x : TypeIdx} (h : x.toNat < ds.length) :
    FuncTypeAt (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse_data {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {dss : List Data} {im : Import}
    (h : NumericImportOK ds.length im) :
    ImportInverse (moduleContextAll (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss))
      im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsMemoriesGlobalsDataModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsMemoriesGlobalsDataModule_syntax_of {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {dss : List Data}
    {xs ys ws zs vs : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss))) = some ys)
    (hw : ms.mapM memorySyntax? = some ws) (hg : gs.mapM globalSyntax? = some zs)
    (hv : dss.mapM dataSyntax? = some vs) :
    moduleSyntax? (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) =
      some (doc [L (K "module" :: (xs ++ ys ++ ws ++ zs ++ vs))]) := by
  have hc : (moduleContextAll (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss)).Ok :=
    (anon_moduleContextAll (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss).types =
    (numericTypesModule ds).types := rfl
  have him : (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss).imports = ims := rfl
  have hme : (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss).memories = ms := rfl
  have hgl : (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss).globals = gs := rfl
  have hda : (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss).data = dss := rfl
  rw [ht, him, hme, hgl, hda, hs, hi, hw, hg, hv]
  simp [typeImportsMemoriesGlobalsDataModule, typeImportsMemoriesGlobalsModule,
    typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

/-- **Production dispatch and S-expression read-back.** No condition on the data bytes. -/
theorem typeImportsMemoriesGlobalsDataModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {dss : List Data}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hv : ∀ d ∈ dss, I32ConstData d) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) = some x ∧
      parseSupported? x = some (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) := by
  obtain ⟨vs, hvs, hpvs⟩ := data_inverse_append
    (fun d hmem => i32ConstData_inverse (hv d hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => i32ConstGlobal_inverse (hg g hmem)) hpvs
  obtain ⟨ws, hws, hpws⟩ := memories_inverse_append
    (fun mt hmem => i32Memory_inverse (hm mt hmem)) hpzs
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_data (ims := ims) (ms := ms) (gs := gs) (dss := dss)
      (hi im hmem)) hpws
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hsyn := typeImportsMemoriesGlobalsDataModule_syntax_of hxs hys hws hzs hvs
  refine ⟨_, hsyn, parseSupported_of_canonical (parseModule_fields ?_) hsyn⟩
  rw [List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_nil vs, hpxs]
  simp [typeImportsMemoriesGlobalsDataModule, typeImportsMemoriesGlobalsModule,
    typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

theorem numericTypeImportsMemoriesGlobalsData_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsMemoriesGlobalsData := by
  rintro m x ⟨ds, ims, ms, gs, dss, hd, hi, hm, hg, hv, rfl⟩ hx
  obtain ⟨y, hy, hp⟩ := typeImportsMemoriesGlobalsDataModule_syntax_readback hd hi hm hg hv
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem i32ConstData_dataOK {d : Data} (hv : I32ConstData d) (hp : PrintableData d) :
    DataOK d := by
  obtain ⟨bytes, mode⟩ := d
  refine ⟨hp, ?_⟩
  rcases hv with hm | ⟨mem, b, hm⟩
  · change mode = _ at hm
    subst hm
    trivial
  · change mode = _ at hm
    subst hm
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact .intConst _ _

theorem numericTypeImportsMemoriesGlobalsData_profile {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    WatProfile m := by
  obtain ⟨ds, ims, ms, gs, dss, hd, hi, hm, hg, hv, rfl⟩ := h
  have h0 := numericTypeImportsMemoriesGlobals_profile ⟨ds, ims, ms, gs, hd, hi, hm, hg, rfl⟩
  refine ⟨h0.1, ?_, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsDataModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    fun d hmem => i32ConstData_dataOK (hv d hmem) (hp d hmem), h0.2.2.2.2.2.2.2⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := hi _ him
  refine ⟨hn, hf, ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsDataModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem dataSubprofile_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (numericTypeImportsMemoriesGlobalsData_profile h hp)
  obtain ⟨m', hpm⟩ := numericTypeImportsMemoriesGlobalsData_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hpm]
  rw [canonicalReadback?_eq hc] at hpm
  exact ⟨x, text, hx, ht, hlex, hpm⟩

theorem dataSubprofile_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hpm⟩ := dataSubprofile_text_roundtrip h hp
  simp [canonicalReadback?, hx, ht, hlex, hpm]

/-- `MemoryGlobal`'s subprofile is the case with no data segments. -/
theorem dataSubprofile_of_memoriesGlobals {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : NumericTypeImportsMemoriesGlobalsData m := by
  obtain ⟨ds, ims, ms, gs, hd, hi, hm, hg, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, [], hd, hi, hm, hg, by simp, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
