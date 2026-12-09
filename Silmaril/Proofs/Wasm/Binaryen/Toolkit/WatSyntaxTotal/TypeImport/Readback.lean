module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module
public import Silmaril.Cli.Text.Thms

@[expose] public section

/-! # Read-back of numeric types followed by function imports

Production inverses for the import field, then dispatch:

* `name_inverse`: on `NameOK`, `nameSyntax?` emits a string atom whose bytes `Unicode.utf8?`
  decodes back to the name (read off the builder's own check);
* `index_inverse`: `indexSyntax?` prints the decimal index and `parseIndex?` reads it back
  (`toNat?_toString`, `Idx.ofNat?_toNat`);
* `funcImport_inverse`: `importSyntax?` and `parseImport?` on a function import whose type index
  the context resolves;
* `parseFields?_cons_import`: one `parseFields?` dispatcher step on an `import` field;
* `types_inverse_append`: #8378's type step over any already-parsed tail.

The module wrapper, profile inclusion and text round trip reuse the canonical wrappers of
`TypeList.Readback` and `renderModule_exec_total`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem name_inverse {s : String} (h : NameOK s) :
    ∃ bs, nameSyntax? s = some (.atom (.str bs)) ∧ Unicode.utf8? bs = some s := by
  obtain ⟨x, hx, -⟩ := nameSyntax?_out h
  simp only [nameSyntax?] at hx ⊢
  by_cases hu : Unicode.utf8? s.toUTF8.data.toList = some s
  · exact ⟨_, ite_eq_left hu, hu⟩
  · rw [ite_eq_right hu] at hx
    cases hx

theorem index_inverse {k : IndexKind} (i : Wasm.Idx k) :
    indexSyntax? i = some (K (toString i.toNat)) ∧
      parseIndex? (k := k) (K (toString i.toNat)) = some i := by
  refine ⟨unsignedSyntax?_ok i.value.isLt, ?_⟩
  simp only [parseIndex?, parseNat?, Cli.Text.toNat?_toString, Option.bind_eq_bind,
    Option.bind_some, Wasm.Idx.ofNat?_toNat]

theorem funcImport_inverse {I : Text.Core.IdCtx} {i : FuncImportDecl}
    (hn : NameOK i.1) (hf : NameOK i.2.1) (ht : ∃ ft, functionType? I i.2.2 = some ft) :
    ∃ y, importSyntax? I i.toImport = some y ∧ parseImport? y = some i.toImport ∧
      ∃ ys, toList? y = some (.atom (.sym "import") :: ys) := by
  obtain ⟨a, b, x⟩ := i
  obtain ⟨ba, ha, hpa⟩ := name_inverse hn
  obtain ⟨bb, hb, hpb⟩ := name_inverse hf
  obtain ⟨ft, hft⟩ := ht
  obtain ⟨hx, hpx⟩ := index_inverse x
  refine ⟨L [K "import", .atom (.str ba), .atom (.str bb),
    L [K "func", L [K "type", K (toString x.toNat)]]], ?_, ?_, ⟨_, toList?_listOf _⟩⟩
  · simp only [FuncImportDecl.toImport, importSyntax?] at hft ha hb hx ⊢
    simp only [hft, ha, hb, hx]
    rfl
  · simp only [parseImport?, parseTypeUse?, toList?_listOf, hpa, hpb, hpx,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl

/-- One `parseFields?` step on an `import` field. -/
theorem parseFields?_cons_import {y : Text.SExp} {ys : List Text.SExp} {im : Import}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "import") :: zs))
    (hi : parseImport? y = some im) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with imports := im :: m.imports } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [hi]
  rfl

theorem imports_inverse {I : Text.Core.IdCtx} {n : Nat} {is : List FuncImportDecl}
    (h : ∀ i ∈ is, FuncImportOK n i)
    (hI : ∀ i ∈ is, ∃ ft, functionType? I i.2.2 = some ft) :
    ∃ ys, (is.map FuncImportDecl.toImport).mapM (importSyntax? I) = some ys ∧
      parseFields? ys = some { imports := is.map FuncImportDecl.toImport } := by
  induction is with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨hn, hf, -⟩ := h i (by simp)
    obtain ⟨y, hy, hpy, hhead⟩ := funcImport_inverse hn hf (hI i (by simp))
    obtain ⟨ys, hys, hpys⟩ :=
      ih (fun i hi => h i (by simp [hi])) (fun i hi => hI i (by simp [hi]))
    refine ⟨y :: ys, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hys]
    · rw [parseFields?_cons_import hhead hpy hpys]
      rfl

/-- #8378's type step, over any tail the dispatcher has already read. -/
theorem types_inverse_append {ds : List NumericDecl} (h : ∀ d ∈ ds, NumericDeclOK d)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : parseFields? rest = some m) :
    ∃ xs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      parseFields? (xs ++ rest) =
        some { m with types := (numericTypesModule ds).types ++ m.types } := by
  induction ds with
  | nil => exact ⟨[], rfl, by simpa [numericTypesModule] using hm⟩
  | cons d ds ih =>
    obtain ⟨hp, hr, hpl, hrl⟩ := h d (by simp)
    obtain ⟨x, hx, hpx⟩ := type_inverse hp hr hpl hrl
    obtain ⟨xs, hxs, hpxs⟩ := ih (fun d hd => h d (by simp [hd]))
    refine ⟨x :: xs, ?_, ?_⟩
    · simp only [numericTypesModule, List.map_cons, List.mapM_cons] at hxs ⊢
      simp [hx, hxs]
    · rw [List.cons_append, parseFields?_cons_type hpx hpxs]
      simp [numericTypesModule]

theorem typeImportModule_typeDefinitions (ds : List NumericDecl) (is : List FuncImportDecl) :
    (typeImportModule ds is).typeDefinitions =
      ds.map fun d => ⟨true, [], .func { params := d.1, results := d.2 }⟩ := by
  simp only [Wasm.Module.typeDefinitions, typeImportModule, numericTypesModule, numericType,
    List.flatMap_map]
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [List.flatMap_cons, ih]

theorem typeImportModule_funcTypeAt {ds : List NumericDecl} {is : List FuncImportDecl}
    {x : TypeIdx} (h : x.toNat < ds.length) : FuncTypeAt (typeImportModule ds is) x := by
  refine ⟨true, [], { params := ds[x.toNat].1, results := ds[x.toNat].2 }, ?_⟩
  rw [typeImportModule_typeDefinitions, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem typeImportModule_syntax_of {ds : List NumericDecl} {is : List FuncImportDecl}
    {xs ys : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : (is.map FuncImportDecl.toImport).mapM
      (importSyntax? (moduleContextAll (typeImportModule ds is))) = some ys) :
    moduleSyntax? (typeImportModule ds is) = some (doc [L (K "module" :: (xs ++ ys))]) := by
  have hc : (moduleContextAll (typeImportModule ds is)).Ok :=
    (anon_moduleContextAll (typeImportModule ds is)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportModule ds is).types = (numericTypesModule ds).types := rfl
  have him : (typeImportModule ds is).imports = is.map FuncImportDecl.toImport := rfl
  rw [ht, him, hs, hi]
  simp [typeImportModule, numericTypesModule]

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportModule_syntax_readback {ds : List NumericDecl} {is : List FuncImportDecl}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ i ∈ is, FuncImportOK ds.length i) :
    ∃ xs ys, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      (is.map FuncImportDecl.toImport).mapM
        (importSyntax? (moduleContextAll (typeImportModule ds is))) = some ys ∧
      moduleSyntax? (typeImportModule ds is) = some (doc [L (K "module" :: (xs ++ ys))]) ∧
      parseSupported? (doc [L (K "module" :: (xs ++ ys))]) = some (typeImportModule ds is) := by
  have hI : ∀ i ∈ is, ∃ ft, functionType? (moduleContextAll (typeImportModule ds is)) i.2.2 =
      some ft := fun i hmem =>
    ctxFor_moduleContextAll _ _ (typeImportModule_funcTypeAt (hi i hmem).2.2)
  obtain ⟨ys, hys, hpys⟩ := imports_inverse hi hI
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hm := typeImportModule_syntax_of hxs hys
  refine ⟨xs, ys, hxs, hys, hm, parseSupported_of_canonical (parseModule_fields ?_) hm⟩
  rw [hpxs]
  simp [typeImportModule, numericTypesModule]

theorem numericTypeImports_parserComplete : CanonicalTreeParserComplete NumericTypeImports := by
  rintro m x ⟨ds, is, hd, hi, rfl⟩ hx
  obtain ⟨xs, ys, -, -, hm, hp⟩ := typeImportModule_syntax_readback hd hi
  rw [hx] at hm
  cases hm
  exact ⟨_, hp⟩

theorem numericTypeImports_profile {m : Wasm.Module} (h : NumericTypeImports m) :
    WatProfile m := by
  obtain ⟨ds, is, hd, hi, rfl⟩ := h
  refine ⟨?_, ?_, by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule],
    by simp [typeImportModule, numericTypesModule]⟩
  · intro rt hrt
    have hrt' : rt ∈ (numericTypesModule ds).types := hrt
    exact (numericTypeList_profile ⟨ds, hd, rfl⟩).1 rt hrt'
  · intro im him
    have him' : im ∈ is.map FuncImportDecl.toImport := him
    obtain ⟨i, hmem, rfl⟩ := List.mem_map.mp him'
    obtain ⟨hn, hf, hx⟩ := hi i hmem
    exact ⟨hn, hf, typeImportModule_funcTypeAt hx⟩

/-- Each executable stage named: canonical tree, rendered WAT text, exact lexical read-back of
the tree, and the supported parser returning the source module. -/
theorem numericTypeImports_text_roundtrip {m : Wasm.Module} (h : NumericTypeImports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ := renderModule_exec_total (numericTypeImports_profile h)
  obtain ⟨m', hp⟩ := numericTypeImports_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeImports_canonicalReadback {m : Wasm.Module} (h : NumericTypeImports m) :
    canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeImports_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
