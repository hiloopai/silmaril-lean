module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction

@[expose] public section

/-! # Read-back of modules ending in exports, with any read-back globals

The dispatch is #8416's (`typeImportsMemoriesGlobalsFuncsExportsModule_syntax_of` and the
preserve-tail list steps), with #8394's `globals_inverse_append` fed by `GlobalReadback` instead
of `i32ConstGlobal_inverse`. The renderer profile takes the globals' `GlobalOK` directly. The
instance `NumConstFunctionsExports` discharges `GlobalReadback` by #8592's
`numConstGlobal_ok`/`numConstGlobal_inverse` and each function by its public per-function lemma.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem readbackGlobalsFuncsExports_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {fs : List Func}
    {es : List Export}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, GlobalInverse g)
    (hf : ∀ f ∈ fs, FuncInverse
      (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es)) f)
    (he : ∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) =
        some x ∧
      parseSupported? x =
        some (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) := by
  obtain ⟨vs, hvs, hpvs⟩ := exports_inverse_append
    (fun e hmem => export_inverse (he e hmem).1 (he e hmem).2)
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨us, hus, hpus⟩ := funcs_inverse_append hf hpvs
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append hg hpus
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

theorem readbackGlobalsFuncsExports_parserComplete :
    CanonicalTreeParserComplete ReadbackGlobalsFuncsExports := by
  rintro m x ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl, hf⟩ hx
  obtain ⟨y, hy, hp⟩ := readbackGlobalsFuncsExports_syntax_readback hd hi hm
    (fun g hmem => (hg g hmem).2) (fun f hmem => (hf f hmem).2) he
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem readbackGlobalsFuncsExports_profile {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) : WatProfile m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, -, hg, he, rfl, hf⟩ := h
  have hp := numericTypeMixedImports_profile ⟨ds, ims, hd, hi, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsMemoriesGlobalsFuncsExportsModule,
      typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
      typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    fun g hmem => (hg g hmem).1,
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

theorem readbackGlobalsFuncsExports_text_roundtrip {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (readbackGlobalsFuncsExports_profile h)
  obtain ⟨m', hp⟩ := readbackGlobalsFuncsExports_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem readbackGlobalsFuncsExports_canonicalReadback {m : Wasm.Module}
    (h : ReadbackGlobalsFuncsExports m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := readbackGlobalsFuncsExports_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

theorem numConstGlobal_readback {g : Global} (h : NumConstGlobal g) : GlobalReadback g :=
  ⟨numConstGlobal_ok h, numConstGlobal_inverse h⟩

/-- #8416's i32-global subprofile is included. -/
theorem readbackGlobalsFuncsExports_of_i32 {m : Wasm.Module}
    (h : TypeImportsMemoriesGlobalsFuncsExports m) : ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl, hf⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm,
    fun g hmem => numConstGlobal_readback (i32ConstGlobal_numConst (hg g hmem)), he, rfl, hf⟩

theorem numConstFunctionsExports_member {m : Wasm.Module} (h : NumConstFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ?_⟩
  rcases hf f hmem with h | h
  · exact ⟨i32ConstFunction_funcOK h, i32ConstFunction_funcInverse h⟩
  · exact ⟨floatConstFunction_funcOK h, floatConstFunction_funcInverse h⟩

/-- #8571's i32-global subprofile is included. -/
theorem numConstFunctionsExports_of_const {m : Wasm.Module} (h : ConstFunctionsExports m) :
    NumConstFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => i32ConstGlobal_numConst (hg g hmem),
    hf, he, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
