module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionField.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Readback

@[expose] public section

/-! # Function-list dispatch and composition under a parametric `FuncInverse`

* `parseFields?_cons_function`: one `parseFields?` step on a `func` field over any tail;
* `funcs_inverse_append`: a generic functions-list step for any functions satisfying
  `FuncInverse I`;
* the composed read-back after #8403's types, imports, memories and globals, with parser
  completeness, profile inclusion and text round trip on `TypeImportsMemoriesGlobalsFuncs`.

No function inverse is proved here; it enters only as the explicit `FuncInverse` condition.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- One `parseFields?` step on a `func` field. -/
theorem parseFields?_cons_function {y : Text.SExp} {ys : List Text.SExp} {f : Func}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "func") :: zs))
    (hf : parseFunction? y = some f) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with funcs := f :: m.funcs } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [hf]
  rfl

/-- **Generic functions-list step.** Functions whose production inverse holds in `I` are
dispatched in order over any tail the dispatcher has already read. -/
theorem funcs_inverse_append {I : Text.Core.IdCtx} {fs : List Func}
    (h : ∀ f ∈ fs, FuncInverse I f) {rest : List Text.SExp} {m : Wasm.Module}
    (hm : parseFields? rest = some m) :
    ∃ us, fs.mapM (functionSyntax? I) = some us ∧
      parseFields? (us ++ rest) = some { m with funcs := fs ++ m.funcs } := by
  induction fs with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons f fs ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h f (by simp)
    obtain ⟨us, hus, hpus⟩ := ih (fun f hf => h f (by simp [hf]))
    refine ⟨y :: us, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hus]
    · rw [List.cons_append, parseFields?_cons_function hhead hpy hpus]
      simp

theorem typeImportsMemoriesGlobalsFuncsModule_funcTypeAt {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {x : TypeIdx} (h : x.toNat < ds.length) :
    FuncTypeAt (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse_funcs {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {im : Import}
    (h : NumericImportOK ds.length im) :
    ImportInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs))
      im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsMemoriesGlobalsFuncsModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsMemoriesGlobalsFuncsModule_syntax_of {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {xs ys ws zs us : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs))) = some ys)
    (hw : ms.mapM memorySyntax? = some ws) (hg : gs.mapM globalSyntax? = some zs)
    (hf : fs.mapM (functionSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs))) = some us) :
    moduleSyntax? (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) =
      some (doc [L (K "module" :: (xs ++ ys ++ ws ++ zs ++ us))]) := by
  have hc : (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs)).Ok :=
    (anon_moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs).types =
    (numericTypesModule ds).types := rfl
  have him : (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs).imports = ims := rfl
  have hme : (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs).memories = ms := rfl
  have hgl : (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs).globals = gs := rfl
  have hfn : (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs).funcs = fs := rfl
  rw [ht, him, hme, hgl, hfn, hs, hi, hw, hg, hf]
  simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
    typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

/-- **Production dispatch and syntax-tree read-back**, under `FuncInverse` for each function in
the module's own context. -/
theorem typeImportsMemoriesGlobalsFuncsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs)) f) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) = some x ∧
      parseSupported? x = some (typeImportsMemoriesGlobalsFuncsModule ds ims ms gs fs) := by
  obtain ⟨us, hus, hpus⟩ := funcs_inverse_append hf
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => i32ConstGlobal_inverse (hg g hmem)) hpus
  obtain ⟨ws, hws, hpws⟩ := memories_inverse_append
    (fun mt hmem => i32Memory_inverse (hm mt hmem)) hpzs
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_funcs (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (hi im hmem)) hpws
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hsyn := typeImportsMemoriesGlobalsFuncsModule_syntax_of hxs hys hws hzs hus
  refine ⟨_, hsyn, parseSupported_of_canonical (parseModule_fields ?_) hsyn⟩
  rw [List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_nil us, hpxs]
  simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
    typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

theorem typeImportsMemoriesGlobalsFuncs_parserComplete :
    CanonicalTreeParserComplete TypeImportsMemoriesGlobalsFuncs := by
  rintro m x ⟨ds, ims, ms, gs, fs, hd, hi, hm, hg, rfl, hf⟩ hx
  obtain ⟨y, hy, hp⟩ := typeImportsMemoriesGlobalsFuncsModule_syntax_readback hd hi hm hg
    (fun f hmem => (hf f hmem).2)
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem typeImportsMemoriesGlobalsFuncs_profile {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : WatProfile m := by
  obtain ⟨ds, ims, ms, gs, fs, hd, hi, -, hg, rfl, hf⟩ := h
  have hp := numericTypeImportsGlobals_profile ⟨ds, ims, gs, hd, hi, hg, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsMemoriesGlobalsFuncsModule,
      typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule], hp.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    fun f hmem => (hf f hmem).1,
    by simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule]⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf', hk⟩ := hi _ him
  refine ⟨hn, hf', ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsFuncsModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsMemoriesGlobalsFuncs_text_roundtrip {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (typeImportsMemoriesGlobalsFuncs_profile h)
  obtain ⟨m', hp⟩ := typeImportsMemoriesGlobalsFuncs_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem typeImportsMemoriesGlobalsFuncs_canonicalReadback {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncs m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := typeImportsMemoriesGlobalsFuncs_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8403's subprofile is the case with no functions, so no `FuncInverse` is needed there. -/
theorem typeImportsMemoriesGlobalsFuncs_of_memoriesGlobals {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : TypeImportsMemoriesGlobalsFuncs m := by
  obtain ⟨ds, ims, ms, gs, hd, hi, hm, hg, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, [], hd, hi, hm, hg, rfl, by simp⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
