module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Context
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeParser
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalPolicy

@[expose] public section

/-! # Read-back of type-only modules with an ordered list of numeric function types

The proof follows the production calls without reducing whole parser or builder calls:

* `parseFields?_cons_type`: one dispatcher step of `parseFields?` on a `type` field, from the
  production parser `parseType?` and the head fact `parseType_head`;
* `types_inverse`: induction over the declarations, using `type_inverse` per declaration, gives
  the canonical field trees and the dispatcher's result on them;
* `numericTypesModule_syntax_of`: the `moduleSyntax?` wrapper around those trees, with the
  identifier context discharged by `anon_moduleContextAll`;
* the `parseModule?`, `parseCanonical?` and `parseSupported?` wrappers.

The text layer is reused unchanged: `numericTypeList_profile` puts these modules in
`WatProfile`, and `renderModule_exec_total` supplies the rendered text and its exact lexical
read-back.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- One `parseFields?` step on a `type` field: the field's type is prepended to the types the
dispatcher read from the remaining fields. -/
theorem parseFields?_cons_type {x : Text.SExp} {xs : List Text.SExp} {rt : RecType}
    {m : Wasm.Module} (ht : parseType? x = some rt) (hm : parseFields? xs = some m) :
    parseFields? (x :: xs) = some { m with types := rt :: m.types } := by
  obtain ⟨ys, hy⟩ := parseType_head ht
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hy]
  simp only [Option.bind_some]
  rw [ht]
  rfl

theorem types_inverse {ds : List NumericDecl} (h : ∀ d ∈ ds, NumericDeclOK d) :
    ∃ xs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      parseFields? xs = some (numericTypesModule ds) := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨hp, hr, hpl, hrl⟩ := h d (by simp)
    obtain ⟨x, hx, hpx⟩ := type_inverse hp hr hpl hrl
    obtain ⟨xs, hxs, hpxs⟩ := ih (fun d hd => h d (by simp [hd]))
    refine ⟨x :: xs, ?_, ?_⟩
    · simp only [numericTypesModule, List.map_cons, List.mapM_cons] at hxs ⊢
      simp [hx, hxs]
    · rw [parseFields?_cons_type hpx hpxs]
      rfl

theorem numericTypesModule_syntax_of {ds : List NumericDecl} {xs : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs) :
    moduleSyntax? (numericTypesModule ds) = some (doc [L (K "module" :: xs)]) := by
  have hc : (moduleContextAll (numericTypesModule ds)).Ok :=
    (anon_moduleContextAll (numericTypesModule ds)).ok
  have hs2 : (List.map (fun d : NumericDecl => numericType d.1 d.2) ds).mapM typeSyntax? =
      some xs := hs
  have hc2 : (moduleContextAll
      { types := ds.map (fun d : NumericDecl => numericType d.1 d.2) }).Ok := hc
  simp [moduleSyntax?, numericTypesModule, hs2, hc2]

theorem parseModule_fields {xs : List Text.SExp} {m : Wasm.Module}
    (hf : parseFields? xs = some m) :
    parseModule? (doc [L (K "module" :: xs)]) = some m := by
  unfold parseModule?
  rw [toList?_listOf]
  change (toList? (listOf (K "module" :: xs))) >>= (fun z =>
      match z with
      | .atom (.sym "module") :: fields => parseFields? fields
      | _ => none) = _
  rw [toList?_listOf]
  exact hf

theorem parseSupported_of_canonical {x : Text.SExp} {m : Wasm.Module}
    (hm : parseModule? x = some m) (hs : moduleSyntax? m = some x) :
    parseSupported? x = some m := by
  have hc : parseCanonical? x = some m := by
    unfold parseCanonical? parseCanonicalWith?
    rw [hm]
    simp [hs]
  unfold parseSupported?
  rw [parseCanonicalWith?_mono _ hc]

/-- **Syntax-tree read-back.** The canonical module tree wraps the field trees produced by the
type production, and `Wat.parseSupported?` returns exactly the module from it. -/
theorem numericTypesModule_syntax_readback {ds : List NumericDecl}
    (h : ∀ d ∈ ds, NumericDeclOK d) :
    ∃ xs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      moduleSyntax? (numericTypesModule ds) = some (doc [L (K "module" :: xs)]) ∧
      parseSupported? (doc [L (K "module" :: xs)]) = some (numericTypesModule ds) := by
  obtain ⟨xs, hs, hf⟩ := types_inverse h
  have hm := numericTypesModule_syntax_of hs
  exact ⟨xs, hs, hm, parseSupported_of_canonical (parseModule_fields hf) hm⟩

theorem numericTypeList_parserComplete : CanonicalTreeParserComplete NumericTypeList := by
  rintro m x ⟨ds, h, rfl⟩ hx
  obtain ⟨xs, -, hm, hp⟩ := numericTypesModule_syntax_readback h
  rw [hx] at hm
  cases hm
  exact ⟨_, hp⟩

theorem numericTypeList_profile {m : Wasm.Module} (h : NumericTypeList m) : WatProfile m := by
  obtain ⟨ds, hd, rfl⟩ := h
  refine ⟨?_, by simp [numericTypesModule], by simp [numericTypesModule],
    by simp [numericTypesModule], by simp [numericTypesModule], by simp [numericTypesModule],
    by simp [numericTypesModule], by simp [numericTypesModule], by simp [numericTypesModule]⟩
  intro rt hrt
  simp only [numericTypesModule, List.mem_map] at hrt
  obtain ⟨d, hdm, rfl⟩ := hrt
  obtain ⟨-, -, hpl, hrl⟩ := hd d hdm
  refine ⟨by simp [numericType, U32Len], fun st hst => ?_⟩
  simp only [numericType, List.mem_singleton] at hst
  subst hst
  exact ⟨by simp [U32Len], hpl, hrl⟩

/-- Each executable stage named: canonical tree, rendered WAT text, exact lexical read-back of
the tree, and the supported parser returning the source module. -/
theorem numericTypeList_text_roundtrip {m : Wasm.Module} (h : NumericTypeList m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total (numericTypeList_profile h)
  obtain ⟨m', hp⟩ := numericTypeList_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeList_canonicalReadback {m : Wasm.Module} (h : NumericTypeList m) :
    canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeList_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
