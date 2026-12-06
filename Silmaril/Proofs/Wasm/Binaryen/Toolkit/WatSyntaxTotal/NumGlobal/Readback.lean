module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Readback
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound

@[expose] public section

/-! # Read-back of defined numeric globals

* `constGlobal_inverse_of`: #8394's `GlobalInverse` for any numeric global whose single
  initializer instruction has a known canonical tree and parse;
* the four instances: `i32` (#8394's `i32Const_tree`/`i32Const_parse`), `i64` (`i64Const_tree`,
  `i64Const_parse`, new here), `f32`/`f64` (the float lane's `f32Const_roundTrip`/
  `f64Const_roundTrip`, through `instructionTree?_of_leaf`);
* the composition after #8388's types and mixed imports, reusing #8394's
  `globals_inverse_append`, `typeImportsGlobalsModule_syntax_of` and the import and type steps.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- `GlobalInverse` for a numeric global initialized by one instruction `c` whose canonical tree
`xs` is read back by `parseInstructions?`. -/
theorem constGlobal_inverse_of {g : Global} {c : Instr} {xs : List Text.SExp}
    (hv : NumVal g.type.value) (hinit : g.init = [c])
    (htree : instructionTree? c = some xs) (hparse : parseInstructions? xs = some [c]) :
    GlobalInverse g := by
  obtain ⟨ty, init⟩ := g
  change init = _ at hinit
  subst hinit
  obtain ⟨y, hy, hpy⟩ := globalType_inverse (g := ty) hv
  refine ⟨L (K "global" :: y :: xs), ?_, ?_, ⟨_, toList?_listOf _⟩⟩
  · have ht : constantSyntax? [c] = some xs := by
      simp only [constantSyntax?, List.mapM_cons, List.mapM_nil, htree]
      simp
    simp only [globalSyntax?, hy, ht]
    rfl
  · simp only [parseGlobal?, toList?_listOf, hpy, hparse, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem i64Const_tree (b : BitVec IntType.i64.width) :
    instructionTree? (.intConst .i64 b) = some [K "i64.const", K (toString b.toNat)] := by
  have h : Leaf (.intConst .i64 b) := .intConst .i64 b
  unfold instructionTree?
  rw [depth_leaf h]
  change (bitsSyntax? (width := IntType.i64.width) b >>= fun x =>
    pure [K "i64.const", x]) = _
  rw [bitsSyntax?_eq (width := IntType.i64.width) b]
  rfl

theorem i64Const_parse (b : BitVec IntType.i64.width) :
    parseInstructions? [K "i64.const", K (toString b.toNat)] = some [.intConst .i64 b] := by
  have hb : b.toNat < 2 ^ 64 := b.isLt
  change parseInstructionsFuel? 5 [K "i64.const", K (toString b.toNat)] = _
  simp only [parseInstructionsFuel?, parseNat?, K, kw, Cli.Text.toNat?_toString, hb,
    Option.bind_eq_bind, Option.bind_some, ↓reduceIte, BitVec.ofNat_toNat, Option.pure_def]
  have hw : BitVec.setWidth 64 b = b := BitVec.setWidth_eq (x := (b : BitVec 64))
  rw [hw]

/-- **The numeric global inverse.** -/
theorem numConstGlobal_inverse {g : Global} (h : NumConstGlobal g) : GlobalInverse g := by
  rcases h with ⟨hv, b, hb⟩ | ⟨hv, b, hb⟩ | ⟨hv, b, hb⟩ | ⟨hv, b, hb⟩
  · exact constGlobal_inverse_of (by rw [hv]; exact .i32) hb (i32Const_tree b) (i32Const_parse b)
  · exact constGlobal_inverse_of (by rw [hv]; exact .i64) hb (i64Const_tree b) (i64Const_parse b)
  · exact constGlobal_inverse_of (by rw [hv]; exact .f32) hb
      (instructionTree?_of_leaf (f32Const_roundTrip b).1) (f32Const_roundTrip b).2
  · exact constGlobal_inverse_of (by rw [hv]; exact .f64) hb
      (instructionTree?_of_leaf (f64Const_roundTrip b).1) (f64Const_roundTrip b).2

theorem numConstGlobal_ok {g : Global} (h : NumConstGlobal g) : GlobalOK g := by
  intro i hi
  rcases h with ⟨-, b, hb⟩ | ⟨-, b, hb⟩ | ⟨-, b, hb⟩ | ⟨-, b, hb⟩ <;>
    (rw [hb, List.mem_singleton] at hi; subst hi)
  · exact .intConst .i32 b
  · exact .intConst .i64 b
  · exact .floatConst .f32 b
  · exact .floatConst .f64 b

theorem i32ConstGlobal_numConst {g : Global} (h : I32ConstGlobal g) : NumConstGlobal g :=
  .inl h

/-! ## Composition after types and mixed imports -/

theorem typeImportsNumGlobals_syntax_readback {ds : List NumericDecl} {ims : List Import}
    {gs : List Global} (hd : ∀ d ∈ ds, NumericDeclOK d)
    (hi : ∀ im ∈ ims, NumericImportOK ds.length im) (hg : ∀ g ∈ gs, NumConstGlobal g) :
    ∃ x, moduleSyntax? (typeImportsGlobalsModule ds ims gs) = some x ∧
      parseSupported? x = some (typeImportsGlobalsModule ds ims gs) := by
  obtain ⟨zs, hzs, hpzs⟩ := globals_inverse_append
    (fun g hmem => numConstGlobal_inverse (hg g hmem))
    (rfl : parseFields? [] = some ({} : Wasm.Module))
  obtain ⟨ys, hys, hpys⟩ := imports_inverse_append
    (fun im hmem => numericImport_inverse_globals (ims := ims) (gs := gs) (hi im hmem)) hpzs
  obtain ⟨xs, hxs, hpxs⟩ := types_inverse_append hd hpys
  have hm := typeImportsGlobalsModule_syntax_of hxs hys hzs
  refine ⟨_, hm, parseSupported_of_canonical (parseModule_fields ?_) hm⟩
  rw [List.append_assoc, ← List.append_nil zs, hpxs]
  simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule]

theorem numericTypeImportsNumGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsNumGlobals := by
  rintro m x ⟨ds, ims, gs, hd, hi, hg, rfl⟩ hx
  obtain ⟨y, hy, hp⟩ := typeImportsNumGlobals_syntax_readback hd hi hg
  rw [hx] at hy
  cases hy
  exact ⟨_, hp⟩

theorem numericTypeImportsNumGlobals_profile {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) : WatProfile m := by
  obtain ⟨ds, ims, gs, hd, hi, hg, rfl⟩ := h
  have hp := numericTypeMixedImports_profile ⟨ds, ims, hd, hi, rfl⟩
  refine ⟨hp.1, ?_, by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    fun g hmem => numConstGlobal_ok (hg g hmem),
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule],
    by simp [typeImportsGlobalsModule, typeImportsModule, numericTypesModule]⟩
  intro im him
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := hi _ him
  refine ⟨hn, hf, ?_⟩
  cases ty with
  | func x => exact typeImportsGlobalsModule_funcTypeAt hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

theorem numericTypeImportsNumGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x ∧
      Wat.parseSupported? x = some m := by
  obtain ⟨x, text, hx, ht, hlex⟩ :=
    renderModule_exec_total (numericTypeImportsNumGlobals_profile h)
  obtain ⟨m', hp⟩ := numericTypeImportsNumGlobals_parserComplete h hx
  have hc : canonicalReadback? m = some m' := by
    simp [canonicalReadback?, hx, ht, hlex, hp]
  rw [canonicalReadback?_eq hc] at hp
  exact ⟨x, text, hx, ht, hlex, hp⟩

theorem numericTypeImportsNumGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsNumGlobals m) : canonicalReadback? m = some m := by
  obtain ⟨x, text, hx, ht, hlex, hp⟩ := numericTypeImportsNumGlobals_text_roundtrip h
  simp [canonicalReadback?, hx, ht, hlex, hp]

/-- #8394's subprofile is included. -/
theorem numericTypeImportsNumGlobals_of_globals {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : NumericTypeImportsNumGlobals m := by
  obtain ⟨ds, ims, gs, hd, hi, hg, rfl⟩ := h
  exact ⟨ds, ims, gs, hd, hi, fun g hmem => i32ConstGlobal_numConst (hg g hmem), rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
