module

public import Silmaril.Wasm.Link.Relational.Defs
public import Silmaril.Wasm.Binaryen.MergeChecked

@[expose] public section

namespace Silmaril.Proofs.Wasm.Link.Relational.Core

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Link.GC
open Silmaril.Wasm.Link.Relational.Core

open Silmaril.Wasm.Binaryen

theorem link_iff {ns : String} {provider consumer result : Module} :
    ((provider, consumer), result) ∈ link ns ↔ link? ns provider consumer = some result := by
  constructor
  · rintro ⟨⟨w⟩, valid⟩
    change Recipe.Assembly ns provider consumer result at w
    have assembled : assemble? ns provider consumer = some result := by
      have typeBound : ¬ 2^32 ≤ provider.typeDefinitions.length +
          consumer.typeDefinitions.length := Nat.not_le_of_gt w.typeBound
      have functionBound : ¬ 2^32 ≤ provider.funcs.length +
          consumer.funcs.length := Nat.not_le_of_gt w.functionBound
      have globalBound : ¬ 2^32 ≤ provider.globals.length +
          consumer.globals.length := Nat.not_le_of_gt w.globalBound
      simp only [assemble?, w.providerProfile, w.consumerProfile, w.providerImports,
        List.isEmpty_nil, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
        Option.bind_eq_bind, w.providerValidation, w.consumerValidation, Option.bind_some,
        ge_iff_le, typeBound, functionBound, globalBound, decide_false, Bool.or_self, w.resolved]
      have types := w.typesRewrite
      have funcs := w.funcsRewrite
      have globals := w.globalsRewrite
      have exports := w.exportsRewrite
      have providerFuncs := w.providerFuncsRewrite
      have providerGlobals := w.providerGlobalsRewrite
      dsimp only [Recipe.relocation, Recipe.identity] at types funcs globals exports providerFuncs providerGlobals
      simp only [types, funcs, globals, exports, providerFuncs, providerGlobals, Option.bind_some,
        Option.pure_def, w.output]
    simp [link?, assembled, validated?, validate?_isSome_iff.mpr valid]
  · intro h
    exact ⟨link?_recipe h, link?_valid h⟩

private theorem mapM_congr_on {A B : Type} {f g : A → Option B} {xs : List A}
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem resolve_retarget {ns : String} {provider consumer : Module}
    (names : ∀ i ∈ consumer.imports, i.moduleName = ns) (pt ct : CModuleType) :
    resolveImports? "merged" provider (retarget "merged" consumer) pt ct =
      resolveImports? ns provider consumer pt ct := by
  unfold resolveImports? retarget
  simp only [List.zip_map_left, List.mapM_map]
  apply mapM_congr_on
  rintro ⟨entry, ty⟩ member
  have name := names entry (List.of_mem_zip member).1
  simp [name]

theorem checkedMerge_pair_sound {ns consumerNamespace : String} {provider consumer result : Module}
    (h : checkedMerge? [(ns, provider),
      (consumerNamespace, consumer)] = some result) : ((provider, consumer), result) ∈ link ns := by
  obtain ⟨merged, backward, _, _, _, _, valid⟩ := checkedMerge?_conditions h
  have names (entry : Import) (member : entry ∈ consumer.imports) :
      entry.moduleName = ns := by
    obtain ⟨j, earlier, q, hq, name⟩ := backward 1 (consumerNamespace, consumer) rfl entry member
    have hj : j = 0 := by omega
    subst j
    cases hq
    exact name.symm
  have mergedLink : link? "merged" provider (retarget "merged" consumer) = some result := by
    simpa [merge?] using merged
  obtain ⟨w⟩ := link?_recipe mergedLink
  refine ⟨⟨{
    providerType := w.providerType
    consumerType := w.consumerType
    imports := w.imports
    types := w.types
    funcs := w.funcs
    globals := w.globals
    exports := w.exports
    providerFuncs := w.providerFuncs
    providerGlobals := w.providerGlobals
    providerProfile := w.providerProfile
    consumerProfile := (MergeChain.inProfile_renamespace "merged" consumer) ▸ w.consumerProfile
    providerImports := w.providerImports
    providerValidation := w.providerValidation
    consumerValidation := validate?_complete (MergeChain.moduleOk_renamespace
      (validate?_sound w.consumerValidation))
    typeBound := w.typeBound
    functionBound := w.functionBound
    globalBound := w.globalBound
    resolved := resolve_retarget names w.providerType w.consumerType ▸ w.resolved
    typesRewrite := w.typesRewrite
    funcsRewrite := w.funcsRewrite
    globalsRewrite := w.globalsRewrite
    exportsRewrite := w.exportsRewrite
    providerFuncsRewrite := w.providerFuncsRewrite
    providerGlobalsRewrite := w.providerGlobalsRewrite
    output := w.output }⟩, valid⟩

end Silmaril.Proofs.Wasm.Link.Relational.Core
