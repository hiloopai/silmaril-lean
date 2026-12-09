module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Basic

@[expose] public section

/-! # Totality of canonical WAT syntax: types -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem printable_cons {x : Text.SExp} {xs : List Text.SExp} (hx : WatPrintable x)
    (hxs : ∀ y ∈ xs, WatPrintable y) : ∀ y ∈ x :: xs, WatPrintable y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem printable_append {xs ys : List Text.SExp} (hx : ∀ y ∈ xs, WatPrintable y)
    (hy : ∀ y ∈ ys, WatPrintable y) : ∀ y ∈ xs ++ ys, WatPrintable y := by
  intro y h
  rcases List.mem_append.mp h with h | h
  · exact hx y h
  · exact hy y h

theorem out_of_eq {o : Option Text.SExp} {x : Text.SExp} (h : o = some x) (p : WatPrintable x) :
    Out o := ⟨x, h, p⟩

theorem heapSyntax?_out (h : HeapType) : Out (heapSyntax? h) := by
  cases h with
  | abstract a => cases a <;> exact ⟨_, rfl, kw_printable (by decide)⟩
  | typeIdx i => exact indexSyntax?_out i

theorem refSyntax?_out (r : RefType) : Out (refSyntax? r) := by
  obtain ⟨x, hx, px⟩ := heapSyntax?_out r.heap
  refine out_of_eq (x := L (K "ref" :: ((if r.nullable then [K "null"] else []) ++ [x])))
    (by rw [refSyntax?, hx]; rfl) (list_printable (by decide) ?_)
  refine printable_append ?_ (printable_cons px (by simp))
  cases r.nullable
  · simp
  · exact printable_cons (kw_printable (by decide)) (by simp)

theorem valueSyntax?_out (t : ValType) : Out (valueSyntax? t) := by
  cases t with
  | num n =>
    rcases n with (_ | _) | (_ | _) <;> exact ⟨_, rfl, kw_printable (by decide)⟩
  | vec v => cases v; exact ⟨_, rfl, kw_printable (by decide)⟩
  | ref r => exact refSyntax?_out r

theorem valuesSyntax?_out (ts : List ValType) :
    ∃ xs, ts.mapM valueSyntax? = some xs ∧ ∀ x ∈ xs, WatPrintable x :=
  mapM_out fun t _ => valueSyntax?_out t

theorem storageSyntax?_out (t : StorageType) : Out (storageSyntax? t) := by
  cases t with
  | val v => exact valueSyntax?_out v
  | packed p => cases p <;> exact ⟨_, rfl, kw_printable (by decide)⟩

theorem fieldTypeSyntax?_out (f : FieldType) : Out (fieldTypeSyntax? f) := by
  obtain ⟨x, hx, px⟩ := storageSyntax?_out f.storage
  cases hm : f.mutability
  · exact ⟨x, by rw [fieldTypeSyntax?, hx]; simp [hm], px⟩
  · exact out_of_eq (x := L [K "mut", x]) (by rw [fieldTypeSyntax?, hx]; simp [hm])
      (list_printable (by decide) (printable_cons px (by simp)))

theorem funcSig_out (ft : FuncType) :
    ∃ ps rs, ft.params.mapM valueSyntax? = some ps ∧ ft.results.mapM valueSyntax? = some rs ∧
      WatPrintable (L [K "func", L (K "param" :: ps), L (K "result" :: rs)]) := by
  obtain ⟨ps, hps, pps⟩ := valuesSyntax?_out ft.params
  obtain ⟨rs, hrs, prs⟩ := valuesSyntax?_out ft.results
  refine ⟨ps, rs, hps, hrs, list_printable (by decide) ?_⟩
  refine printable_cons (list_printable (by decide) pps)
    (printable_cons (list_printable (by decide) prs) (by simp))

theorem compositeSyntax?_out {ct : CompositeType} (h : CompositeOK ct) :
    Out (compositeSyntax? ct) := by
  cases ct with
  | func ft =>
    obtain ⟨ps, rs, hps, hrs, p⟩ := funcSig_out ft
    have hc : ¬ (ft.params.length ≥ 2 ^ 32 ∨ ft.results.length ≥ 2 ^ 32) := by
      have := h; simp only [CompositeOK, U32Len] at this; omega
    exact out_of_eq (by rw [compositeSyntax?, ite_eq_right (by simpa using hc), hps, hrs]; rfl) p
  | struct fs =>
    obtain ⟨xs, hxs, pxs⟩ := mapM_out (xs := fs) (f := fieldTypeSyntax?) (P := WatPrintable)
      fun f _ => fieldTypeSyntax?_out f
    have hc : ¬ fs.length ≥ 2 ^ 32 := by have := h; simp only [CompositeOK, U32Len] at this; omega
    exact out_of_eq (x := L [K "struct", L (K "field" :: xs)])
      (by rw [compositeSyntax?, ite_eq_right (by simpa using hc), hxs]; rfl)
      (list_printable (by decide) (printable_cons (list_printable (by decide) pxs) (by simp)))
  | array f =>
    obtain ⟨x, hx, px⟩ := fieldTypeSyntax?_out f
    exact out_of_eq (x := L [K "array", x]) (by rw [compositeSyntax?, hx]; rfl)
      (list_printable (by decide) (printable_cons px (by simp)))

theorem subTypeSyntax?_out {st : SubType} (h : SubTypeOK st) : Out (subTypeSyntax? st) := by
  obtain ⟨xs, hxs, pxs⟩ := mapM_out (xs := st.supertypes) (f := indexSyntax?) (P := WatPrintable)
    fun x _ => indexSyntax?_out (k := .type_) x
  obtain ⟨b, hb, pb⟩ := compositeSyntax?_out h.2
  have hc : ¬ st.supertypes.length ≥ 2 ^ 32 := by have := h.1; simp only [U32Len] at this; omega
  refine out_of_eq (x := L (K "sub" :: ((if st.final_ then [K "final"] else []) ++ xs ++ [b])))
    (by rw [subTypeSyntax?, ite_eq_right (by simpa using hc), hxs, hb]; rfl)
    (list_printable (by decide) ?_)
  refine printable_append (printable_append ?_ pxs) (printable_cons pb (by simp))
  cases st.final_
  · simp
  · exact printable_cons (kw_printable (by decide)) (by simp)

theorem recTypeSyntax?_out {rt : RecType} (h : RecTypeOK rt) : Out (recTypeSyntax? rt) := by
  obtain ⟨xs, hxs, pxs⟩ := mapM_out (f := subTypeSyntax?) (P := WatPrintable)
    fun st hst => subTypeSyntax?_out (h.2 st hst)
  have hc : ¬ rt.types.length ≥ 2 ^ 32 := by have := h.1; simp only [U32Len] at this; omega
  refine out_of_eq (x := L (K "rec" :: xs.map fun b => L [K "type", b]))
    (by rw [recTypeSyntax?, ite_eq_right (by simpa using hc), hxs]; rfl) (list_printable (by decide) ?_)
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact list_printable (by decide) (printable_cons (pxs b hb) (by simp))

theorem typeSyntax?_out {rt : RecType} (h : RecTypeOK rt) : Out (typeSyntax? rt) := by
  unfold typeSyntax?
  split
  · rename_i ft
    have hl := (h.2 _ (List.mem_singleton_self _)).2
    obtain ⟨ps, rs, hps, hrs, p⟩ := funcSig_out ft
    have hc : ¬ (ft.params.length ≥ 2 ^ 32 ∨ ft.results.length ≥ 2 ^ 32) := by
      simp only [CompositeOK, U32Len] at hl; omega
    exact out_of_eq (by rw [ite_eq_right (by simpa using hc), hps, hrs]; rfl)
      (list_printable (s := "type") (by decide) (printable_cons p (by simp)))
  · exact recTypeSyntax?_out h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
