module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryParser

@[expose] public section

/-! # Read-back of types, imports, `i32` memories and defined `i32` globals

Reuses #8379's `memory_inverse` and `parseMemory_head` for `MemoryInverse`, adds one
`parseFields?` step on a `memory` field and a generic preserve-tail memories step, and composes
`globals_inverse_append`, `memories_inverse_append`, `imports_inverse_append` and the type step.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem i32Memory_inverse {mt : MemoryType} (ha : mt.address = .i32) : MemoryInverse mt := by
  obtain ⟨y, hy, hpy⟩ := memory_inverse ha
  exact ⟨y, hy, hpy, parseMemory_head hpy⟩

/-- One `parseFields?` step on a `memory` field. -/
theorem parseFields?_cons_memory {y : Text.SExp} {ys : List Text.SExp} {mt : MemoryType}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "memory") :: zs))
    (hmt : parseMemory? y = some mt) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with memories := mt :: m.memories } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [hmt]
  rfl

/-- **Generic memories-list step** over any already-parsed tail. -/
theorem memories_inverse_append {ms : List MemoryType} (h : ∀ mt ∈ ms, MemoryInverse mt)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : parseFields? rest = some m) :
    ∃ ws, ms.mapM memorySyntax? = some ws ∧
      parseFields? (ws ++ rest) = some { m with memories := ms ++ m.memories } := by
  induction ms with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons mt ms ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h mt (by simp)
    obtain ⟨ws, hws, hpws⟩ := ih (fun mt hmt => h mt (by simp [hmt]))
    refine ⟨y :: ws, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hws]
    · rw [List.cons_append, parseFields?_cons_memory hhead hpy hpws]
      simp

theorem typeImportsMemoriesGlobalsModule_funcTypeAt {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {x : TypeIdx}
    (h : x.toNat < ds.length) : FuncTypeAt (typeImportsMemoriesGlobalsModule ds ims ms gs) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse_memories {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {im : Import} (h : NumericImportOK ds.length im) :
    ImportInverse (moduleContextAll (typeImportsMemoriesGlobalsModule ds ims ms gs)) im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsMemoriesGlobalsModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsMemoriesGlobalsModule_syntax_of {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {xs ys ws zs : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax?
      (moduleContextAll (typeImportsMemoriesGlobalsModule ds ims ms gs))) = some ys)
    (hw : ms.mapM memorySyntax? = some ws) (hg : gs.mapM globalSyntax? = some zs) :
    moduleSyntax? (typeImportsMemoriesGlobalsModule ds ims ms gs) =
      some (doc [L (K "module" :: (xs ++ ys ++ ws ++ zs))]) := by
  have hc : (moduleContextAll (typeImportsMemoriesGlobalsModule ds ims ms gs)).Ok :=
    (anon_moduleContextAll (typeImportsMemoriesGlobalsModule ds ims ms gs)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsMemoriesGlobalsModule ds ims ms gs).types =
    (numericTypesModule ds).types := rfl
  have him : (typeImportsMemoriesGlobalsModule ds ims ms gs).imports = ims := rfl
  have hme : (typeImportsMemoriesGlobalsModule ds ims ms gs).memories = ms := rfl
  have hgl : (typeImportsMemoriesGlobalsModule ds ims ms gs).globals = gs := rfl
  rw [ht, him, hme, hgl, hs, hi, hw, hg]
  simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
    numericTypesModule]

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsMemoriesGlobalsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsModule ds ims ms gs) = some x ∧
      parseSupported? x = some (typeImportsMemoriesGlobalsModule ds ims ms gs) := by
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => i32ConstGlobal_inverse (hg g hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨ws, hws, hpws⟩ := memories_inverse_append
    (fun mt hmem => i32Memory_inverse (hm mt hmem)) hpzs
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_memories (ims := ims) (ms := ms) (gs := gs)
      (hi im hmem)) hpws
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hsyn := typeImportsMemoriesGlobalsModule_syntax_of hxs hys hws hzs
  refine ⟨_, hsyn, parseSupported_of_canonical (parseModule_fields ?_) hsyn⟩
  rw [List.append_assoc, List.append_assoc, ← List.append_nil zs, hpxs]
  simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
    numericTypesModule]

theorem numericTypeImportsMemoriesGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsMemoriesGlobals := by
  rintro m x ⟨ds, ims, ms, gs, hd, hi, hm, hg, rfl⟩ hx
  obtain ⟨y, hy, hp⟩ := typeImportsMemoriesGlobalsModule_syntax_readback hd hi hm hg
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem numericTypeImportsMemoriesGlobals_profile {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : WatProfile m := by
  obtain ⟨ds, ims, ms, gs, hd, hi, -, hg, rfl⟩ := h
  have hp := numericTypeImportsGlobals_profile ⟨ds, ims, gs, hd, hi, hg, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule,
      typeImportsModule, numericTypesModule], hp.2.2.2.1,
    by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule],
    by simp [typeImportsMemoriesGlobalsModule, typeImportsGlobalsModule, typeImportsModule,
      numericTypesModule]⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := hi _ him
  refine ⟨hn, hf, ?_⟩
  cases ty with
  | func x => exact typeImportsMemoriesGlobalsModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem numericTypeImportsMemoriesGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (numericTypeImportsMemoriesGlobals_profile h)
  obtain ⟨m', hp⟩ := numericTypeImportsMemoriesGlobals_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeImportsMemoriesGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeImportsMemoriesGlobals_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8394's subprofile is the case with no memories. -/
theorem numericTypeImportsMemoriesGlobals_of_globals {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : NumericTypeImportsMemoriesGlobals m := by
  obtain ⟨ds, ims, gs, hd, hi, hg, rfl⟩ := h
  exact ⟨ds, ims, [], gs, hd, hi, by simp, hg, rfl⟩

/-- #8379's singleton memory module is the case with one memory and nothing else. -/
theorem numericTypeImportsMemoriesGlobals_of_memoryOnly {mt : MemoryType}
    (ha : mt.address = .i32) : NumericTypeImportsMemoriesGlobals (memoryOnlyModule mt) :=
  ⟨[], [], [mt], [], by simp, by simp, by simpa using ha, by simp, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
