module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Instructions

@[expose] public section

/-! # Read-back of defined `i32` globals

* `bitsSyntax?_eq`, `i32Const_tree`, `i32Const_parse`: the canonical `i32.const` spelling and
  its parse, for every 32-bit pattern;
* `i32ConstGlobal_inverse`: `GlobalInverse` for `I32ConstGlobal`, from #8388's
  `globalType_inverse` and the literal inverse;
* `parseFields?_cons_global` and `globals_inverse_append`: one dispatcher step on a `global`
  field, and a generic, kind-agnostic globals-list step over any already-parsed tail;
* the composition with #8388's types and mixed imports, profile inclusion and text round trip.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem bitsSyntax?_eq {width : Nat} (b : BitVec width) :
    bitsSyntax? b = some (K (toString b.toNat)) := by
  obtain ⟨x, hx, -⟩ := bitsSyntax?_out b
  have hx' := hx
  unfold bitsSyntax? at hx'
  by_cases hm : b ∈ ValuesExamples.inCands width (toString b.toNat).toList
  · unfold bitsSyntax?
    exact ite_eq_left hm
  · rw [ite_eq_right hm] at hx'
    cases hx'

theorem i32Const_tree (b : BitVec IntType.i32.width) :
    instructionTree? (.intConst .i32 b) = some [K "i32.const", K (toString b.toNat)] := by
  have h : Leaf (.intConst .i32 b) := .intConst .i32 b
  unfold instructionTree?
  rw [depth_leaf h]
  change (bitsSyntax? (width := IntType.i32.width) b >>= fun x =>
    pure [K "i32.const", x]) = _
  rw [bitsSyntax?_eq (width := IntType.i32.width) b]
  rfl

theorem i32Const_parse (b : BitVec IntType.i32.width) :
    parseInstructions? [K "i32.const", K (toString b.toNat)] = some [.intConst .i32 b] := by
  have hb : b.toNat < 2 ^ 32 := b.isLt
  change parseInstructionsFuel? 5 [K "i32.const", K (toString b.toNat)] = _
  simp only [parseInstructionsFuel?, parseNat?, K, kw, Cli.Text.toNat?_toString, hb,
    Option.bind_eq_bind, Option.bind_some, ↓reduceIte, BitVec.ofNat_toNat, Option.pure_def]
  have hw : BitVec.setWidth 32 b = b := BitVec.setWidth_eq (x := (b : BitVec 32))
  rw [hw]

theorem i32ConstGlobal_inverse {g : Global} (h : I32ConstGlobal g) : GlobalInverse g := by
  obtain ⟨ty, init⟩ := g
  obtain ⟨hv, b, hb⟩ := h
  change init = _ at hb
  change ty.value = _ at hv
  subst hb
  obtain ⟨y, hy, hpy⟩ := globalType_inverse (g := ty) (by rw [hv]; exact .i32)
  refine ⟨L (K "global" :: y :: [K "i32.const", K (toString b.toNat)]), ?_, ?_,
    ⟨_, toList?_listOf _⟩⟩
  · have ht : constantSyntax? [.intConst .i32 b] =
        some [K "i32.const", K (toString b.toNat)] := by
      simp only [constantSyntax?, List.mapM_cons, List.mapM_nil, i32Const_tree]
      rfl
    simp only [globalSyntax?, hy, ht]
    rfl
  · simp only [parseGlobal?, toList?_listOf, hpy, i32Const_parse, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

/-- One `parseFields?` step on a `global` field. -/
theorem parseFields?_cons_global {y : Text.SExp} {ys : List Text.SExp} {g : Global}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "global") :: zs))
    (hg : parseGlobal? y = some g) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with globals := g :: m.globals } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [hg]
  rfl

/-- **Generic globals-list step.** Globals whose production inverse holds are dispatched in
order over any tail the dispatcher has already read. -/
theorem globals_inverse_append {gs : List Global} (h : ∀ g ∈ gs, GlobalInverse g)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : parseFields? rest = some m) :
    ∃ zs, gs.mapM globalSyntax? = some zs ∧
      parseFields? (zs ++ rest) = some { m with globals := gs ++ m.globals } := by
  induction gs with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons g gs ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h g (by simp)
    obtain ⟨zs, hzs, hpzs⟩ := ih (fun g hg => h g (by simp [hg]))
    refine ⟨y :: zs, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hzs]
    · rw [List.cons_append, parseFields?_cons_global hhead hpy hpzs]
      simp

theorem typeImportsGlobalsModule_funcTypeAt {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} {x : TypeIdx} (h : x.toNat < ds.length) :
    FuncTypeAt (typeImportsGlobalsModule ds ims gs) x :=
  typeImportModule_funcTypeAt (is := []) h

theorem numericImport_inverse_globals {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} {im : Import} (h : NumericImportOK ds.length im) :
    ImportInverse (moduleContextAll (typeImportsGlobalsModule ds ims gs)) im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  cases ty with
  | func x =>
    exact funcImport_inverse' hn hf
      (ctxFor_moduleContextAll _ _ (typeImportsGlobalsModule_funcTypeAt hk))
  | global g => exact globalImport_inverse hn hf hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem typeImportsGlobalsModule_syntax_of {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} {xs ys zs : List Text.SExp}
    (hs : (numericTypesModule ds).types.mapM typeSyntax? = some xs)
    (hi : ims.mapM (importSyntax? (moduleContextAll (typeImportsGlobalsModule ds ims gs))) =
      some ys)
    (hg : gs.mapM globalSyntax? = some zs) :
    moduleSyntax? (typeImportsGlobalsModule ds ims gs) =
      some (doc [L (K "module" :: (xs ++ ys ++ zs))]) := by
  have hc : (moduleContextAll (typeImportsGlobalsModule ds ims gs)).Ok :=
    (anon_moduleContextAll (typeImportsGlobalsModule ds ims gs)).ok
  unfold moduleSyntax?
  simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ht : (typeImportsGlobalsModule ds ims gs).types = (numericTypesModule ds).types := rfl
  have him : (typeImportsGlobalsModule ds ims gs).imports = ims := rfl
  have hgl : (typeImportsGlobalsModule ds ims gs).globals = gs := rfl
  rw [ht, him, hgl, hs, hi, hg]
  simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsGlobalsModule_syntax_readback {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, NumericImportOK ds.length im) (hg : ∀ g ∈ gs, I32ConstGlobal g) :
    ∃ xs ys zs, (numericTypesModule ds).types.mapM typeSyntax? = some xs ∧
      ims.mapM (importSyntax? (moduleContextAll (typeImportsGlobalsModule ds ims gs))) =
        some ys ∧
      gs.mapM globalSyntax? = some zs ∧
      moduleSyntax? (typeImportsGlobalsModule ds ims gs) =
        some (doc [L (K "module" :: (xs ++ ys ++ zs))]) ∧
      parseSupported? (doc [L (K "module" :: (xs ++ ys ++ zs))]) =
        some (typeImportsGlobalsModule ds ims gs) := by
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append (fun g hmem => i32ConstGlobal_inverse (hg g hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_globals (ims := ims) (gs := gs) (hi im hmem)) hpzs
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hm := typeImportsGlobalsModule_syntax_of hxs hys hzs
  refine ⟨xs, ys, zs, hxs, hys, hzs, hm,
    parseSupported_of_canonical (parseModule_fields ?_) hm⟩
  rw [List.append_assoc, ← List.append_nil zs, hpxs]
  simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

theorem numericTypeImportsGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsGlobals := by
  rintro m x ⟨ds, ims, gs, hd, hi, hg, rfl⟩ hx
  obtain ⟨xs, ys, zs, -, -, -, hm, hp⟩ := typeImportsGlobalsModule_syntax_readback hd hi hg
  rw [hx] at hm
  cases hm
  exact ⟨_, hp⟩

theorem numericTypeImportsGlobals_profile {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : WatProfile m := by
  obtain ⟨ds, ims, gs, hd, hi, hg, rfl⟩ := h
  have hp := numericTypeMixedImports_profile ⟨ds, ims, hd, hi, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    ?_, by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule]⟩
  · intro im him
    obtain ⟨a, b, ty⟩ := im
    obtain ⟨hn, hf, hk⟩ := hi _ him
    refine ⟨hn, hf, ?_⟩
    cases ty with
    | func x => exact typeImportsGlobalsModule_funcTypeAt hk
    | global _ => trivial
    | tag _ => exact hk.elim
    | memory _ => exact hk.elim
    | table _ => exact hk.elim
  · intro g hmem
    obtain ⟨-, b, hb⟩ := hg g hmem
    intro i hi
    rw [hb, List.mem_singleton] at hi
    subst hi
    exact .intConst .i32 b

/-- Each executable stage named: canonical tree, rendered WAT text, exact lexical read-back of
the tree, and the supported parser returning the source module. -/
theorem numericTypeImportsGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (numericTypeImportsGlobals_profile h)
  obtain ⟨m', hp⟩ := numericTypeImportsGlobals_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeImportsGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeImportsGlobals_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8388's subprofile is the case with no defined globals. -/
theorem numericTypeImportsGlobals_of_mixedImports {m : Wasm.Module}
    (h : NumericTypeMixedImports m) : NumericTypeImportsGlobals m := by
  obtain ⟨ds, ims, hd, hi, rfl⟩ := h
  exact ⟨ds, ims, [], hd, hi, by simp, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
