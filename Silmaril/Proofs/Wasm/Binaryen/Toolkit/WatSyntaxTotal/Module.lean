module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Context

@[expose] public section

/-! # Totality of canonical WAT syntax: module fields and modules -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [mapM_length hxs]

theorem str_printable {bs : List UInt8} (h : LiteralBytes bs) :
    WatPrintable (.atom (.str bs) : Text.SExp) := .atom h

theorem nameSyntax?_out {s : String} (h : NameOK s) : Out (nameSyntax? s) := by
  refine ⟨_, ?_, str_printable h⟩
  simp only [nameSyntax?]
  rw [ite_eq_left (show Unicode.utf8? s.toUTF8.data.toList = some s from Unicode.utf8?_utf8 s)]

theorem exportSyntax?_out {e : Export} (h : NameOK e.name) : Out (exportSyntax? e) := by
  obtain ⟨n, hn, pn⟩ := nameSyntax?_out h
  obtain ⟨name, index⟩ := e
  cases index with
  | func x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨L [K "export", n, L [K "func", y]], by simp only [exportSyntax?, hn, hy]; rfl,
      list_printable (by decide) (printable_cons pn
        (printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)))⟩
  | memory x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨L [K "export", n, L [K "memory", y]], by simp only [exportSyntax?, hn, hy]; rfl,
      list_printable (by decide) (printable_cons pn
        (printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)))⟩
  | global x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨L [K "export", n, L [K "global", y]], by simp only [exportSyntax?, hn, hy]; rfl,
      list_printable (by decide) (printable_cons pn
        (printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)))⟩
  | tag x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨L [K "export", n, L [K "tag", y]], by simp only [exportSyntax?, hn, hy]; rfl,
      list_printable (by decide) (printable_cons pn
        (printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)))⟩
  | table x =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨L [K "export", n, L [K "table", y]], by simp only [exportSyntax?, hn, hy]; rfl,
      list_printable (by decide) (printable_cons pn
        (printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)))⟩

theorem limits_out (l : Limits) : OutL (memoryLimitsSyntax? l) := by
  obtain ⟨a, ha, pa⟩ := unsignedSyntax?_out (width := 64) l.min.isLt
  cases hm : l.max with
  | none => exact ⟨[a], by simp only [memoryLimitsSyntax?, ha, hm]; rfl, printable_cons pa (by simp)⟩
  | some mx =>
    obtain ⟨b, hb, pb⟩ := unsignedSyntax?_out (width := 64) mx.isLt
    exact ⟨[a, b], by simp only [memoryLimitsSyntax?, ha, hm, hb]; rfl,
      printable_cons pa (printable_cons pb (by simp))⟩

theorem addr_printable (a : AddrType) :
    ∀ x ∈ (match a with | .i32 => [] | .i64 => [K "i64"] : List Text.SExp), WatPrintable x := by
  cases a
  · simp
  · exact printable_cons (kw_printable (by decide)) (by simp)

theorem memoryTypeSyntax?_out (mt : MemoryType) : OutL (memoryTypeSyntax? mt) := by
  obtain ⟨xs, hxs, pxs⟩ := limits_out mt.limits
  exact ⟨_, by simp only [memoryTypeSyntax?, hxs]; rfl, printable_append (addr_printable _) pxs⟩

theorem memorySyntax?_out (mt : MemoryType) : Out (memorySyntax? mt) := by
  obtain ⟨xs, hxs, pxs⟩ := memoryTypeSyntax?_out mt
  exact ⟨L (K "memory" :: xs), by simp only [memorySyntax?, hxs]; rfl, list_printable (by decide) pxs⟩

theorem tableTypeSyntax?_out (tt : TableType) : OutL (tableTypeSyntax? tt) := by
  obtain ⟨xs, hxs, pxs⟩ := limits_out tt.limits
  obtain ⟨r, hr, pr⟩ := refSyntax?_out tt.element
  exact ⟨_, by simp only [tableTypeSyntax?, hxs, hr]; rfl,
    printable_append (printable_append (addr_printable _) pxs) (printable_cons pr (by simp))⟩

theorem globalTypeSyntax?_out (g : GlobalType) : Out (globalTypeSyntax? g) := by
  obtain ⟨v, hv, pv⟩ := valueSyntax?_out g.value
  cases hm : g.mutability
  · exact ⟨v, by simp only [globalTypeSyntax?, hv, hm]; rfl, pv⟩
  · exact ⟨L [K "mut", v], by simp only [globalTypeSyntax?, hv, hm]; rfl,
      list_printable (by decide) (printable_cons pv (by simp))⟩

theorem globalSyntax?_out {g : Global} (h : GlobalOK g) : Out (globalSyntax? g) := by
  obtain ⟨t, ht, pt⟩ := globalTypeSyntax?_out g.type
  obtain ⟨xs, hxs, pxs⟩ := constantSyntax?_out h
  exact ⟨L (K "global" :: t :: xs), by simp only [globalSyntax?, ht, hxs]; rfl,
    list_printable (by decide) (printable_cons pt pxs)⟩

theorem dataSyntax?_out {d : Data} (h : DataOK d) : Out (dataSyntax? d) := by
  obtain ⟨hb, hm⟩ := h
  have pp := str_printable hb
  cases hmode : d.mode with
  | passive =>
    exact ⟨_, by simp only [dataSyntax?, hmode]; rfl,
      list_printable (s := "data") (by decide) (printable_cons pp (by simp))⟩
  | active mem off =>
    rw [hmode] at hm
    obtain ⟨y, hy, py⟩ := indexSyntax?_out mem
    obtain ⟨xs, hxs, pxs⟩ := constantSyntax?_out hm
    exact ⟨_, by simp only [dataSyntax?, hmode, hy, hxs]; rfl,
      list_printable (s := "data") (by decide)
        (printable_cons (list_printable (by decide) (printable_cons py (by simp)))
          (printable_cons (list_printable (by decide) pxs) (printable_cons pp (by simp))))⟩

theorem tableSyntax?_out {t : Table} (h : TableOK t) : Out (tableSyntax? t) := by
  obtain ⟨ty, hty, pty⟩ := tableTypeSyntax?_out t.type
  by_cases hd : defaultTableInit t = true
  · exact ⟨_, by simp only [tableSyntax?, hty, hd]; rfl, list_printable (by decide) pty⟩
  · rcases h with h | ⟨hne, hc⟩
    · exact absurd h hd
    obtain ⟨xs, hxs, pxs⟩ := mapM_out (xs := t.init) (f := instructionSyntax?)
      (P := fun xs => WatPrintable (L xs)) fun i hi => (leafK_out (hc i hi)).list
    have hne' : xs.map L ≠ [] := by
      intro e
      have h1 := congrArg List.length e
      have hl := mapM_length hxs
      simp only [List.length_map, List.length_nil] at h1
      exact hne (List.length_eq_zero_iff.mp (by omega))
    refine ⟨L (K "table" :: (ty ++ xs.map L)), ?_, list_printable (by decide) ?_⟩
    · simp only [tableSyntax?, hty, hd, foldedInitializerSyntax?, hxs]
      simp [hne']
    · refine printable_append pty ?_
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact pxs y hy

theorem tagSyntax?_out {m : Wasm.Module} {I : Text.Core.IdCtx} (hI : CtxFor m I) {t : TagType}
    (h : FuncTypeAt m t) : Out (tagSyntax? I t) := by
  obtain ⟨ft, hft⟩ := hI t h
  obtain ⟨y, hy, py⟩ := indexSyntax?_out t
  exact ⟨L [K "tag", L [K "type", y]], by simp only [tagSyntax?, hft, hy]; rfl,
    list_printable (by decide) (printable_cons (list_printable (by decide)
      (printable_cons py (by simp))) (by simp))⟩

theorem elemSyntax?_out {e : Elem} (h : ElemOK e) : Out (elemSyntax? e) := by
  obtain ⟨hl, hi, hm⟩ := h
  have hc : ¬ e.init.length ≥ 2 ^ 32 := by simp only [U32Len] at hl; omega
  obtain ⟨r, hr, pr⟩ := refSyntax?_out e.type
  obtain ⟨items, hitems, pitems⟩ := mapM_out (xs := e.init) (f := constantSyntax?)
    (P := fun xs => ∀ x ∈ xs, WatPrintable x) fun x hx => constantSyntax?_out (hi x hx)
  have prest : ∀ x ∈ r :: items.map fun xs => L (K "item" :: xs), WatPrintable x := by
    refine printable_cons pr ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact list_printable (by decide) (pitems y hy)
  cases hmode : e.mode with
  | passive =>
    exact ⟨_, by simp only [elemSyntax?, hc, hr, hitems, hmode]; rfl,
      list_printable (s := "elem") (by decide) prest⟩
  | declarative =>
    exact ⟨_, by simp only [elemSyntax?, hc, hr, hitems, hmode]; rfl,
      list_printable (s := "elem") (by decide) (printable_cons (kw_printable (by decide)) prest)⟩
  | active t off =>
    rw [hmode] at hm
    obtain ⟨y, hy, py⟩ := indexSyntax?_out t
    obtain ⟨xs, hxs, pxs⟩ := constantSyntax?_out hm
    exact ⟨_, by simp only [elemSyntax?, hc, hr, hitems, hmode, hy, hxs]; rfl,
      list_printable (s := "elem") (by decide)
        (printable_cons (list_printable (by decide) (printable_cons py (by simp)))
          (printable_cons (list_printable (by decide) pxs) prest))⟩

theorem importSyntax?_out {m : Wasm.Module} {I : Text.Core.IdCtx} (hI : CtxFor m I) {im : Import}
    (h : ImportOK m im) : Out (importSyntax? I im) := by
  obtain ⟨mn, nm, ty⟩ := im
  obtain ⟨hmn, hnm, hty⟩ := h
  obtain ⟨a, ha, pa⟩ := nameSyntax?_out hmn
  obtain ⟨b, hb, pb⟩ := nameSyntax?_out hnm
  have head : ∀ {z : Text.SExp}, WatPrintable z → WatPrintable (L [K "import", a, b, z]) :=
    fun pz => list_printable (by decide) (printable_cons pa (printable_cons pb (printable_cons pz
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

theorem functionSyntax?_out {m : Wasm.Module} {I : Text.Core.IdCtx} (hI : CtxFor m I)
    (hA : Anon I) {f : Func} (h : FuncOK m f) : Out (functionSyntax? I f) := by
  obtain ⟨hty, hl, hb⟩ := h
  obtain ⟨ft, hft⟩ := hI f.type hty
  have hc : ¬ f.locals.length ≥ 2 ^ 32 := by simp only [U32Len] at hl; omega
  let lc : Text.Core.IdCtx :=
    { locals := List.replicate ft.params.length none ++ f.locals.map (fun _ => none) }
  have hlc : Anon lc := by
    refine ⟨by simp [lc], by simp [lc], by simp [lc], by simp [lc], by simp [lc], by simp [lc],
      by simp [lc], by simp [lc], ?_, by simp [lc], by simp [lc]⟩
    intro x hx
    simp only [lc, List.mem_append, List.mem_replicate, List.mem_map] at hx
    rcases hx with ⟨-, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
  have hok : (I ++ lc).Ok := (hA.append hlc).ok
  have hI' : CtxFor m (I ++ lc) := ctxFor_append hI rfl
  obtain ⟨y, hy, py⟩ := indexSyntax?_out f.type
  obtain ⟨ls, hls, pls⟩ := valuesSyntax?_out f.locals
  obtain ⟨ps, hps, pps⟩ := mapM_out (xs := f.body) (f := instructionTreeAt? (I ++ lc))
    (P := fun xs => ∀ x ∈ xs, WatPrintable x) fun i hi => treeAt?_out (hb i hi) hI'
  refine ⟨L (K "func" :: L [K "type", y] :: L (K "local" :: ls) :: ps.flatten), ?_,
    list_printable (by decide) (printable_cons (list_printable (by decide)
      (printable_cons py (by simp))) (printable_cons (list_printable (by decide) pls)
        (printable_flatten pps)))⟩
  have hdec : decide ((I ++ lc).Ok) = true := decide_eq_true hok
  simp only [lc] at hdec hps
  simp only [functionSyntax?, hft, hc, hy, hls, Option.bind_eq_bind, Option.bind_some,
    ite_false, hdec, Bool.not_true, Bool.false_eq_true, hps]
  rfl

theorem startSyntax?_out (x : FuncIdx) : Out (startSyntax? x) := by
  obtain ⟨y, hy, py⟩ := indexSyntax?_out x
  exact ⟨L [K "start", y], by simp only [startSyntax?, hy]; rfl,
    list_printable (by decide) (printable_cons py (by simp))⟩

/-! ## Modules -/

theorem fields_out {α : Type} {f : α → Option Text.SExp} {P : α → Prop} {xs : List α}
    (hf : ∀ x, P x → Out (f x)) (h : ∀ x ∈ xs, P x) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ y ∈ ys, WatPrintable y :=
  mapM_out fun x hx => hf x (h x hx)

theorem moduleSyntax?_out {m : Wasm.Module} (h : WatProfile m) :
    ∃ x, moduleSyntax? m = some x ∧ WatDocument x := by
  obtain ⟨hty, him, htg, hgl, htb, hfn, hda, hel, hex⟩ := h
  have hA := anon_moduleContextAll m
  have hI := ctxFor_moduleContextAll m
  obtain ⟨ts, hts, pts⟩ := fields_out (fun _ h => typeSyntax?_out h) hty
  obtain ⟨ims, hims, pims⟩ := fields_out (fun _ h => importSyntax?_out hI h) him
  obtain ⟨tgs, htgs, ptgs⟩ := fields_out (P := FuncTypeAt m) (fun _ h => tagSyntax?_out hI h) htg
  obtain ⟨ms, hms, pms⟩ := fields_out (P := fun _ => True) (xs := m.memories)
    (fun mt _ => memorySyntax?_out mt) (fun _ _ => trivial)
  obtain ⟨gs, hgs, pgs⟩ := fields_out (fun _ h => globalSyntax?_out h) hgl
  obtain ⟨tbs, htbs, ptbs⟩ := fields_out (fun _ h => tableSyntax?_out h) htb
  obtain ⟨fs, hfs, pfs⟩ := fields_out (fun _ h => functionSyntax?_out hI hA h) hfn
  obtain ⟨ds, hds, pds⟩ := fields_out (fun _ h => dataSyntax?_out h) hda
  obtain ⟨els, hels, pels⟩ := fields_out (fun _ h => elemSyntax?_out h) hel
  obtain ⟨ss, hss, pss⟩ := fields_out (P := fun _ => True) (xs := m.start.toList)
    (fun x _ => startSyntax?_out x) (fun _ _ => trivial)
  obtain ⟨es, hes, pes⟩ := fields_out (fun _ h => exportSyntax?_out h) hex
  refine ⟨doc [L (K "module" :: (ts ++ ims ++ tgs ++ ms ++ gs ++ tbs ++ fs ++ ds ++ els ++ ss ++ es))],
    ?_, ⟨_, rfl, fun x hx => ?_⟩⟩
  · have hok : decide (moduleContextAll m).Ok = true := decide_eq_true hA.ok
    simp only [moduleSyntax?, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts, hims,
      htgs, hms, hgs, htbs, hfs, hds, hels, hss, hes]
    rfl
  · simp only [List.mem_singleton] at hx
    subst hx
    refine list_printable (by decide) ?_
    repeat' first
      | exact printable_append ‹_› ‹_›
      | apply printable_append
    all_goals assumption

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
