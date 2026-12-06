module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Thms
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Readback

@[expose] public section

/-! # The byte profile: canonical syntax is byte-printable, and its text read-back

The builder emits string atoms only in `nameSyntax?` (import and export names) and in
`dataSyntax?` (the payload), so only the import, export, data and module totality lemmas are
redone for `WatBytePrintable`. Everything else is lifted from the existing `WatPrintable` lemmas
by `watPrintable_bytes`. The text read-back then comes from `renderWatDocument?_complete_bytes`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-! ## Byte-printable output -/

/-- Successful output that is `WatBytePrintable`. -/
def OutB (o : Option Text.SExp) : Prop := ∃ x, o = some x ∧ WatBytePrintable x

theorem outB_of_out {o : Option Text.SExp} (h : Out o) : OutB o :=
  let ⟨x, hx, px⟩ := h
  ⟨x, hx, watPrintable_bytes px⟩

theorem liftB {xs : List Text.SExp} (h : ∀ x ∈ xs, WatPrintable x) :
    ∀ x ∈ xs, WatBytePrintable x :=
  fun x hx => watPrintable_bytes (h x hx)

theorem listB {s : String} {xs : List Text.SExp} (h : KwOK s)
    (hxs : ∀ x ∈ xs, WatBytePrintable x) : WatBytePrintable (L (K s :: xs)) := by
  refine .list ?_ ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact watPrintable_bytes (kw_printable h)
    · exact hxs x hx
  · intro t ht
    simp only [List.head?_cons, Option.some.injEq] at ht
    cases ht
    exact h.2.2.2

theorem consB {x : Text.SExp} {xs : List Text.SExp} (hx : WatBytePrintable x)
    (hxs : ∀ y ∈ xs, WatBytePrintable y) : ∀ y ∈ x :: xs, WatBytePrintable y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem appendB {xs ys : List Text.SExp} (hx : ∀ y ∈ xs, WatBytePrintable y)
    (hy : ∀ y ∈ ys, WatBytePrintable y) : ∀ y ∈ xs ++ ys, WatBytePrintable y := by
  intro y h
  rcases List.mem_append.mp h with h | h
  · exact hx y h
  · exact hy y h

/-! ## The two string sources -/

/-- **A name** is the string atom of its UTF-8 encoding, byte-printable under the length bound. -/
theorem nameSyntax?_outB {s : String} (h : NameBytesOK s) :
    nameSyntax? s = some (.atom (.str s.toUTF8.data.toList)) ∧
      WatBytePrintable (.atom (.str s.toUTF8.data.toList) : Text.SExp) := by
  refine ⟨?_, .atom h⟩
  simp only [nameSyntax?]
  rw [ite_eq_left (show Unicode.utf8? s.toUTF8.data.toList = some s from Unicode.utf8?_utf8 s)]

/-- **A data payload** is the string atom of its raw bytes. -/
theorem dataSyntax?_outB {d : Data} (h : DataBytesOK d) : OutB (dataSyntax? d) := by
  obtain ⟨hb, hm⟩ := h
  have pp : WatBytePrintable (.atom (.str d.bytes.data.toList) : Text.SExp) := .atom hb
  cases hmode : d.mode with
  | passive =>
    exact ⟨_, by simp only [dataSyntax?, hmode]; rfl,
      listB (s := "data") (by decide) (consB pp (by simp))⟩
  | active mem off =>
    rw [hmode] at hm
    obtain ⟨y, hy, py⟩ := indexSyntax?_out mem
    obtain ⟨xs, hxs, pxs⟩ := constantSyntax?_out hm
    exact ⟨_, by simp only [dataSyntax?, hmode, hy, hxs]; rfl,
      listB (s := "data") (by decide)
        (consB (listB (by decide) (consB (watPrintable_bytes py) (by simp)))
          (consB (listB (by decide) (liftB pxs)) (consB pp (by simp))))⟩

theorem exportSyntax?_outB {e : Export} (h : NameBytesOK e.name) : OutB (exportSyntax? e) := by
  obtain ⟨hn, pn⟩ := nameSyntax?_outB h
  obtain ⟨name, index⟩ := e
  have tail : ∀ (k : String) {y : Text.SExp}, KwOK k → WatPrintable y →
      WatBytePrintable (L [K "export", .atom (.str name.toUTF8.data.toList), L [K k, y]]) :=
    fun k _ hk py => listB (by decide) (consB pn
      (consB (listB hk (consB (watPrintable_bytes py) (by simp))) (by simp)))
  cases index with
  | func x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [exportSyntax?, hn, hy]; rfl, tail "func" (by decide) py⟩
  | memory x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [exportSyntax?, hn, hy]; rfl, tail "memory" (by decide) py⟩
  | global x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [exportSyntax?, hn, hy]; rfl, tail "global" (by decide) py⟩
  | tag x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [exportSyntax?, hn, hy]; rfl, tail "tag" (by decide) py⟩
  | table x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [exportSyntax?, hn, hy]; rfl, tail "table" (by decide) py⟩

theorem importSyntax?_outB {m : Wasm.Module} {I : Text.Core.IdCtx} (hI : CtxFor m I)
    {im : Import} (h : ImportBytesOK m im) : OutB (importSyntax? I im) := by
  obtain ⟨mn, nm, ty⟩ := im
  obtain ⟨hmn, hnm, hty⟩ := h
  obtain ⟨ha, pa⟩ := nameSyntax?_outB hmn
  obtain ⟨hb, pb⟩ := nameSyntax?_outB hnm
  have head : ∀ {z : Text.SExp}, WatPrintable z →
      WatBytePrintable (L [K "import", .atom (.str mn.toUTF8.data.toList),
        .atom (.str nm.toUTF8.data.toList), z]) :=
    fun pz => listB (by decide) (consB pa (consB pb (consB (watPrintable_bytes pz)
      (by simp))))
  cases ty with
  | func x =>
    obtain ⟨ft, hft⟩ := hI x hty
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [importSyntax?, hft, ha, hb, hy]; rfl,
      head (list_printable (s := "func") (by decide) (printable_cons (list_printable (by decide)
        (printable_cons py (by simp))) (by simp)))⟩
  | tag x =>
    obtain ⟨ft, hft⟩ := hI x hty
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨_, by simp only [importSyntax?, hft, ha, hb, hy]; rfl,
      head (list_printable (s := "tag") (by decide) (printable_cons (list_printable (by decide)
        (printable_cons py (by simp))) (by simp)))⟩
  | global g =>
    obtain ⟨t, ht, pt⟩ := globalTypeSyntax?_out g
    exact ⟨_, by simp only [importSyntax?, ha, hb, ht]; rfl,
      head (list_printable (s := "global") (by decide) (printable_cons pt (by simp)))⟩
  | memory mt =>
    obtain ⟨xs, hxs, pxs⟩ := memoryTypeSyntax?_out mt
    exact ⟨_, by simp only [importSyntax?, ha, hb, hxs]; rfl,
      head (list_printable (s := "memory") (by decide) pxs)⟩
  | table tt =>
    obtain ⟨xs, hxs, pxs⟩ := tableTypeSyntax?_out tt
    exact ⟨_, by simp only [importSyntax?, ha, hb, hxs]; rfl,
      head (list_printable (s := "table") (by decide) pxs)⟩

/-! ## Modules -/

theorem fieldsB_out {α : Type} {f : α → Option Text.SExp} {P : α → Prop} {xs : List α}
    (hf : ∀ x, P x → OutB (f x)) (h : ∀ x ∈ xs, P x) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ y ∈ ys, WatBytePrintable y :=
  mapM_out fun x hx => hf x (h x hx)

theorem moduleSyntax?_outB {m : Wasm.Module} (h : WatProfileBytes m) :
    ∃ x, moduleSyntax? m = some x ∧ WatByteDocument x := by
  obtain ⟨hty, him, htg, hgl, htb, hfn, hda, hel, hex⟩ := h
  have hA := anon_moduleContextAll m
  have hI := ctxFor_moduleContextAll m
  obtain ⟨ts, hts, pts⟩ := fields_out (fun _ h => typeSyntax?_out h) hty
  obtain ⟨ims, hims, pims⟩ := fieldsB_out (fun _ h => importSyntax?_outB hI h) him
  obtain ⟨tgs, htgs, ptgs⟩ := fields_out (P := FuncTypeAt m) (fun _ h => tagSyntax?_out hI h) htg
  obtain ⟨ms, hms, pms⟩ := fields_out (P := fun _ => True) (xs := m.memories)
    (fun mt _ => memorySyntax?_out mt) (fun _ _ => trivial)
  obtain ⟨gs, hgs, pgs⟩ := fields_out (fun _ h => globalSyntax?_out h) hgl
  obtain ⟨tbs, htbs, ptbs⟩ := fields_out (fun _ h => tableSyntax?_out h) htb
  obtain ⟨fs, hfs, pfs⟩ := fields_out (fun _ h => functionSyntax?_out hI hA h) hfn
  obtain ⟨ds, hds, pds⟩ := fieldsB_out (fun _ h => dataSyntax?_outB h) hda
  obtain ⟨els, hels, pels⟩ := fields_out (fun _ h => elemSyntax?_out h) hel
  obtain ⟨ss, hss, pss⟩ := fields_out (P := fun _ => True) (xs := m.start.toList)
    (fun x _ => startSyntax?_out x) (fun _ _ => trivial)
  obtain ⟨es, hes, pes⟩ := fieldsB_out (fun e h => exportSyntax?_outB (e := e) h) hex
  refine ⟨doc [L (K "module" ::
      (ts ++ ims ++ tgs ++ ms ++ gs ++ tbs ++ fs ++ ds ++ els ++ ss ++ es))], ?_,
    ⟨_, rfl, fun x hx => ?_⟩⟩
  · have hok : decide (moduleContextAll m).Ok = true := decide_eq_true hA.ok
    simp only [moduleSyntax?, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts, hims,
      htgs, hms, hgs, htbs, hfs, hds, hels, hss, hes]
    rfl
  · simp only [List.mem_singleton] at hx
    subst hx
    exact listB (by decide) (appendB (appendB (appendB (appendB (appendB (appendB (appendB
      (appendB (appendB (appendB (liftB pts) pims) (liftB ptgs)) (liftB pms)) (liftB pgs))
      (liftB ptbs)) (liftB pfs)) pds) (liftB pels)) (liftB pss)) pes)

theorem watProfile_bytes {m : Wasm.Module} (h : WatProfile m) : WatProfileBytes m := by
  obtain ⟨hty, him, htg, hgl, htb, hfn, hda, hel, hex⟩ := h
  refine ⟨hty, fun im hi => ?_, htg, hgl, htb, hfn, fun d hd => ?_, hel,
    fun e he => (hex e he).2⟩
  · obtain ⟨h1, h2, h3⟩ := him im hi
    exact ⟨h1.2, h2.2, h3⟩
  · obtain ⟨h1, h2⟩ := hda d hd
    exact ⟨h1.2, h2⟩

/-- **The byte profile suffices for the renderer and the read-back lexer.** -/
theorem renderModule_exec_total_bytes {m : Wasm.Module} (h : WatProfileBytes m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x := by
  obtain ⟨x, hx, hd⟩ := moduleSyntax?_outB h
  obtain ⟨text, ht, hlex⟩ := renderWatDocument?_complete_bytes hd
  exact ⟨x, text, hx, ht, hlex⟩

/-- Text read-back from any canonical-tree parser completeness under the byte profile. -/
theorem canonicalReadback_of_parserComplete_bytes {P : Wasm.Module → Prop}
    (hc : CanonicalTreeParserComplete P) {m : Wasm.Module} (hp : P m) (hb : WatProfileBytes m) :
    canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total_bytes hb
  obtain ⟨m', hpm⟩ := hc hp hx
  have hr : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hpm]
  rw [hr, canonicalReadback?_eq hr]

/-! ## Data segments with raw bytes -/

theorem i32ConstData_dataBytesOK {d : Data} (hv : I32ConstData d)
    (hl : U32Len d.bytes.data.toList) : DataBytesOK d := by
  obtain ⟨bytes, mode⟩ := d
  refine ⟨hl, ?_⟩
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

theorem dataSubprofile_profileBytes {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hl : ∀ d ∈ m.data, U32Len d.bytes.data.toList) :
    WatProfileBytes m := by
  obtain ⟨ds, ims, ms, gs, dss, hd, hi, hm, hg, hv, rfl⟩ := h
  have h0 := watProfile_bytes
    (numericTypeImportsMemoriesGlobals_profile ⟨ds, ims, ms, gs, hd, hi, hm, hg, rfl⟩)
  refine ⟨h0.1, ?_, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsDataModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    fun d hmem => i32ConstData_dataBytesOK (hv d hmem) (hl d hmem), h0.2.2.2.2.2.2.2⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := hi _ him
  refine ⟨hn.2, hf.2, ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsDataModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem dataSubprofile_canonicalReadback_bytes {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hl : ∀ d ∈ m.data, U32Len d.bytes.data.toList) :
    canonicalReadback? m = some m :=
  canonicalReadback_of_parserComplete_bytes numericTypeImportsMemoriesGlobalsData_parserComplete h
    (dataSubprofile_profileBytes h hl)

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
