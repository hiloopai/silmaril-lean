module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Instructions

@[expose] public section

/-! # Totality of canonical WAT syntax: the anonymous identifier context -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Every identifier of the context is absent. -/
def Anon (I : Text.Core.IdCtx) : Prop :=
  (∀ x ∈ I.types, x = none) ∧ (∀ x ∈ I.tags, x = none) ∧ (∀ x ∈ I.globals, x = none) ∧
    (∀ x ∈ I.mems, x = none) ∧ (∀ x ∈ I.tables, x = none) ∧ (∀ x ∈ I.funcs, x = none) ∧
    (∀ x ∈ I.datas, x = none) ∧ (∀ x ∈ I.elems, x = none) ∧ (∀ x ∈ I.locals, x = none) ∧
    (∀ x ∈ I.labels, x = none) ∧ ∀ f ∈ I.fields, ∀ x ∈ f, x = none

theorem distinct_of_none {l : List (Option String)} (h : ∀ x ∈ l, x = none) : Distinct l := by
  unfold Distinct
  rw [List.filterMap_eq_nil_iff.mpr (fun x hx => by rw [h x hx]; rfl)]
  exact List.nodup_nil

theorem Anon.ok {I : Text.Core.IdCtx} (h : Anon I) : I.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨distinct_of_none h1, distinct_of_none h2, distinct_of_none h3, distinct_of_none h4,
    distinct_of_none h5, distinct_of_none h6, distinct_of_none h7, distinct_of_none h8,
    distinct_of_none h9, distinct_of_none h10, fun f hf => distinct_of_none (h11 f hf)⟩

theorem none_append {a b : List (Option String)} (ha : ∀ x ∈ a, x = none)
    (hb : ∀ x ∈ b, x = none) : ∀ x ∈ a ++ b, x = none := fun x hx =>
  (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Anon.append {I J : Text.Core.IdCtx} (hI : Anon I) (hJ : Anon J) : Anon (I ++ J) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hI
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hJ
  exact ⟨none_append a1 b1, none_append a2 b2, none_append a3 b3, none_append a4 b4,
    none_append a5 b5, none_append a6 b6, none_append a7 b7, none_append a8 b8,
    none_append a9 b9, none_append a10 b10,
    fun f hf => (List.mem_append.mp hf).elim (a11 f) (b11 f)⟩

theorem anon_empty : Anon {} := by simp [Anon]

theorem anon_concat {Is : List Text.Core.IdCtx} (h : ∀ I ∈ Is, Anon I) :
    Anon (Text.Core.IdCtx.concat Is) := by
  induction Is with
  | nil => exact anon_empty
  | cons I Is ih =>
    exact (h I (List.mem_cons_self ..)).append (ih fun J hJ => h J (List.mem_cons_of_mem _ hJ))

theorem anon_typeContext (rt : RecType) : Anon (typeContext rt) := by
  refine ⟨by simp [typeContext], by simp [typeContext], by simp [typeContext], by simp [typeContext],
    by simp [typeContext], by simp [typeContext], by simp [typeContext], by simp [typeContext],
    by simp [typeContext], by simp [typeContext], ?_⟩
  intro f hf x hx
  simp only [typeContext, List.mem_map] at hf
  obtain ⟨st, -, rfl⟩ := hf
  cases hb : st.body <;> simp_all [compositeNames]

theorem anon_importContext (im : Import) : Anon (importContext im) := by
  unfold importContext
  split <;> simp [Anon]

theorem anon_moduleContextAll (m : Wasm.Module) : Anon (moduleContextAll m) := by
  unfold moduleContextAll
  refine anon_concat fun I hI => ?_
  simp only [moduleFieldsAll, typeFields, importFields, tagFields, memoryFields, globalFields,
    tableFields, functionFields, dataFields, elemFields, startFields, exportFields,
    List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_def] at hI
  rcases hI with ((((((((((⟨rt, -, rfl⟩ | ⟨im, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)
  · exact anon_typeContext rt
  · exact anon_importContext im
  all_goals simp [Anon]

/-! ## Type definitions -/

theorem concat_typedefs : ∀ (Is : List Text.Core.IdCtx),
    (Text.Core.IdCtx.concat Is).typedefs = Is.flatMap (·.typedefs)
  | [] => rfl
  | I :: Is => by
    show I.typedefs ++ (Text.Core.IdCtx.concat Is).typedefs = _
    rw [concat_typedefs Is, List.flatMap_cons]

/-- The type-definition entries of a list of recursion groups. -/
def groupDefs (L : List RecType) : List (Option (RecType × Nat)) :=
  L.flatMap fun rt => (List.range rt.types.length).map fun i => some (rt, i)

theorem moduleContextAll_typedefs (m : Wasm.Module) :
    (moduleContextAll m).typedefs = groupDefs m.types := by
  unfold moduleContextAll
  rw [concat_typedefs]
  simp only [moduleFieldsAll, List.map_append, List.flatMap_append, typeFields, importFields,
    tagFields, memoryFields, globalFields, tableFields, functionFields, dataFields, elemFields,
    startFields, exportFields, List.flatMap_map]
  have himp : ∀ im : Import, (importContext im).typedefs = [] := fun im => by
    unfold importContext; split <;> rfl
  simp [himp, groupDefs, typeContext]

theorem groupDefs_get : ∀ (L : List RecType) (k : Nat) (st : SubType),
    (L.flatMap RecType.types)[k]? = some st →
      ∃ rt n, (groupDefs L)[k]? = some (some (rt, n)) ∧ rt.types[n]? = some st
  | [], k, st, h => by simp at h
  | rt :: L, k, st, h => by
    simp only [List.flatMap_cons] at h
    simp only [groupDefs, List.flatMap_cons]
    by_cases hk : k < rt.types.length
    · rw [List.getElem?_append_left hk] at h
      refine ⟨rt, k, ?_, h⟩
      rw [List.getElem?_append_left (by simpa using hk)]
      simp [hk]
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨rt', n, h1, h2⟩ := groupDefs_get L _ st h
      refine ⟨rt', n, ?_, h2⟩
      rw [List.getElem?_append_right (by simp; omega)]
      simpa [groupDefs] using h1

theorem functionType?_of {m : Wasm.Module} {I : Text.Core.IdCtx}
    (hI : I.typedefs = groupDefs m.types) : CtxFor m I := by
  rintro y ⟨fin, sups, ft, h⟩
  obtain ⟨rt, n, h1, h2⟩ := groupDefs_get m.types y.toNat _ h
  refine ⟨ft, ?_⟩
  unfold functionType?
  rw [hI, h1]
  simp [h2]

theorem ctxFor_moduleContextAll (m : Wasm.Module) : CtxFor m (moduleContextAll m) :=
  functionType?_of (moduleContextAll_typedefs m)

theorem ctxFor_append {m : Wasm.Module} {I J : Text.Core.IdCtx} (hI : CtxFor m I)
    (hJ : J.typedefs = []) : CtxFor m (I ++ J) := by
  intro y hy
  obtain ⟨ft, h⟩ := hI y hy
  refine ⟨ft, ?_⟩
  unfold functionType? at h ⊢
  have : (I ++ J).typedefs = I.typedefs := by
    show I.typedefs ++ J.typedefs = _; rw [hJ, List.append_nil]
  rw [this]; exact h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
