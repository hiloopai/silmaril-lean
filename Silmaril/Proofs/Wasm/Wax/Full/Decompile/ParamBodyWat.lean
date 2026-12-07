module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLayout
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLex
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the named-locals shell with any `WatBody`

These are `DWatLayout`, `DWatLex` and `DWatModule` restated for any `WatBody`. Each `DFn`-specific
body fact is replaced by the matching `WatBody` field:
* flat lines, pre-layout fixed and non-empty: `flat`, `fixed`, `ne`;
* the word atoms: `toks`;
* atoms, and no type hints: `atoms`, `hints`;
* the `Source.expr?` read: `read`.

The lemmas that do not depend on the body are reused from those modules.
* **Layout.** Pre-layout leaves `bLowered b` unchanged (`preLayout_b`), giving
  `renderModule_bLowered`.
* **Reader.** `bAllPieces`, `btext_chars`, `bAllPieces_wf`, `ball_toks` and `bbracket_trees`, giving
  `sexpWatFullExec_bWatText`.
* **Module.**
  * The field: `header_b`, `locals_b`, `typeUse_b`, `func_b`, `field_bFn`, `hint_bFn`.
  * The module: `module_b` and `parseSupported_b`.
  * The composition: `textCore_renderModule_bLowered`.
* **`DFn` as an instance**: `dBody`, `bLowered_dBody`, `bCore_dBody`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Target.Text
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout
  (checkFields_ok mapM_singleton flatten_singletons forIn_fst funcRefs digits_id)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout
  (J fill_chunks dTypeField aliases_locals dtype_aliases typeUse_aliases local_word pow32_le
    fieldLines_dtype)

/-! ## Layout -/

abbrev bFnField (b : WatBody) : Text.ModuleField :=
  .func (some "f_0") (dTypeUse b.t) (dlLocals b.t b.nl) (b.B) ["run"] none

theorem bLowered_fields (b : WatBody) : (bLowered b).fields = [dTypeField b.t, bFnField b] := rfl


theorem bfn_aliases (b : WatBody) (ds : Aliases.Defs) :
    Aliases.field ds (bFnField b) = .ok [bFnField b] := by
  have hb := (b.fixed).aliases ds
  have hl := aliases_locals b.t ds (dlLocals b.t b.nl) (by simp [dlLocals])
  have ht := typeUse_aliases b.t ds
  simp only [bind, Except.bind, pure, Except.pure] at hl
  simp only [bFnField, Aliases.field, ht, hl, hb, bind, Except.bind, pure, Except.pure]

/-! ## Pre-layout: the module -/

theorem noIf_b (b : WatBody) : (bLowered b).fields.any Wat.hasIfAnnotation = false := by
  rw [bLowered_fields]
  simp [(b.fixed).ifFree]
  rfl

theorem expandChecked_b (b : WatBody) :
    SugarExpand.expandChecked (bLowered b) = .ok (bLowered b) := by
  have hc : SugarExpand.check.checkFields (bLowered b).fields = .ok () := by
    rw [bLowered_fields]
    exact checkFields_ok _ (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rfl
      · exact (b.fixed).check)
  have hm : (bLowered b).fields.map SugarExpand.field = (bLowered b).fields := by
    rw [bLowered_fields]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨rfl, by simp only [bFnField, SugarExpand.field, (b.fixed).sugar]⟩
  simp only [SugarExpand.expandChecked, SugarExpand.check, hc, SugarExpand.expand, hm]
  rfl

theorem aliases_b (b : WatBody) : Aliases.expand (bLowered b) = .ok (bLowered b) := by
  have hf : ∀ ds, (bLowered b).fields.mapM (Aliases.field ds) =
      .ok ((bLowered b).fields.map fun x => [x]) := by
    intro ds
    refine mapM_singleton _ _ ?_
    intro g hg
    rw [bLowered_fields] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact dtype_aliases b.t ds
    · exact bfn_aliases b ds
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure, flatten_singletons]

theorem funcRefs_b (b : WatBody) : (bLowered b).fields.flatMap funcRefs = [] := by
  rw [bLowered_fields]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact (List.append_eq_nil_iff.mpr ⟨rfl, (b.fixed).refFree⟩)

theorem declareRefs_b (b : WatBody) : Resolve.declareRefs (bLowered b) = bLowered b := by
  unfold Resolve.declareRefs
  simp only [Id.run]
  split
  · rfl
  · generalize hX : (forIn (m := Id) (bLowered b).fields _ _) = X
    have h1 : X.1 = [] := by
      rw [← hX, forIn_fst funcRefs _ ?hF, funcRefs_b]
      · rfl
      case hF =>
        intro a s
        cases a
        all_goals simp only [funcRefs, List.append_nil]
        case «export» n k i => cases k <;> exact ⟨_, rfl⟩
        all_goals first
          | exact ⟨_, rfl⟩
          | (split <;> exact ⟨_, rfl⟩)
    show (if (List.foldl _ [] X.1).isEmpty = true then _ else _) = _
    rw [h1]
    rfl

theorem preLayout_b (b : WatBody) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (bLowered b)))) = .ok (bLowered b) := by
  rw [expandChecked_b]
  show Aliases.expand (Resolve.declareRefs (bLowered b)) = _
  rw [declareRefs_b, aliases_b]

/-! ## Flat lines, named locals included -/


/-! ## The layout -/

theorem bB_ne (b : WatBody) : b.B ≠ [] := b.ne

theorem fieldLines_dtype (t : Silmaril.Wasm.IntType) :
    Wat.fieldLines .plain 0 (dTypeField t) = .ok (Wat.recLines 0 (dTypeRec t)) := rfl

theorem fieldLines_bfn (b : WatBody) :
    Wat.fieldLines .plain 0 (bFnField b) = .ok (Wat.funcHeadLines 0 dHead
      (Wat.sigItems (dTypeUse b.t)) ++ Wat.fillLines 1 (bLocalItems b) ++
      (b.B).map (fun ins => (⟨1, flatText (dWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]) := by
  have hb : (b.B).isEmpty = false := by simpa using bB_ne b
  have hl := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.instrsLines_flat 1 dWords
    (b.B) (b.flat)
  simp only [Wat.fieldLines, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hl, bind, Except.bind, pure, Except.pure, dHead, bLocalItems, dTypeUse, Option.map_some,
    Option.getD_some, Option.map_none, Option.getD_none, List.append_nil]

/-- Every local item `(local $x_k T)` is non-empty and fits at column `2`. -/
theorem localItems_fit_b (b : WatBody) :
    ∀ y ∈ bLocalItems b, y ≠ "" ∧ 2 + y.length ≤ Wat.margin := by
  intro y hy
  simp only [bLocalItems, dlLocals, List.map_map, List.mem_map, List.mem_range,
    Function.comp] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  have hw := (local_word (2 + j) (by have := b.bounded; have := pow32_le; omega)).2
  have hv : (Wat.valType (tval b.t)).length = 3 := by cases b.t <;> rfl
  have hk : (Wat.optId (some (Convert.localName (2 + j)))) =
      [Wat.idx (.id (Convert.localName (2 + j)))] := rfl
  simp only [hk, Wat.paren, List.cons_append, List.nil_append]
  rw [String.intercalate_cons_of_ne_nil (by simp), String.intercalate_cons_of_ne_nil (by simp),
    String.intercalate_singleton]
  constructor
  · intro h
    have := congrArg String.length h
    simp at this
  · simp only [String.length_append]
    have : ("local" : String).length = 5 := rfl
    have : (" " : String).length = 1 := rfl
    have : ("(" : String).length = 1 := rfl
    have : (")" : String).length = 1 := rfl
    simp [Wat.margin]
    omega

/-- **The layout**: Wax's native printer renders `bLowered b` as `bWatText b chunks`, for a
chunking `chunks` of its local items into non-empty lines. -/
theorem renderModule_bLowered (b : WatBody) :
    ∃ chunks : List (List String), chunks.flatten = bLocalItems b ∧
      (∀ ch ∈ chunks, ch ≠ []) ∧
      Wat.renderModule .plain (bLowered b) = .ok (bWatText b chunks) := by
  obtain ⟨chunks, hfill, hflat, hne⟩ := fill_chunks 2 (bLocalItems b) (localItems_fit_b b)
  refine ⟨chunks, hflat, hne, ?_⟩
  unfold Wat.renderModule
  simp only [noIf_b, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    expandChecked_b, declareRefs_b, aliases_b, bind, Except.bind, pure, Except.pure]
  rw [bLowered_fields]
  simp only [List.mapM_cons, List.mapM_nil, fieldLines_dtype, fieldLines_bfn, bind, Except.bind,
    pure, Except.pure, Except.map]
  have hfl : Wat.fillLines 1 (bLocalItems b) =
      chunks.map (fun c => (⟨1, " ".intercalate c⟩ : Wat.Line)) := by
    simp [Wat.fillLines, hfill, J]
  have hn : (bLowered b).name = none := rfl
  simp [hn, bWatText, bWatLines, hfl, List.flatten_cons, List.map_append]


/-! ## Reader -/

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append
  brackets brackets_elems)

/-- All pieces, for an index chunking `ics` of the declared locals. -/
def bAllPieces (b : WatBody) (ics : List (List Nat)) : List FPiece :=
  dTypePieces b.t ++ dHeadPieces b.t ++ ics.flatMap (chunkPieces b.t) ++
    (b.B).flatMap (fun ins => flinePieces (dWords ins)) ++ [.rp, .nl]

theorem bLocalItems_eq (b : WatBody) :
    bLocalItems b = ((List.range b.nl).map (2 + ·)).map (dItem b.t) := by
  simp [bLocalItems, dlLocals, dItem, Function.comp_def]

theorem btext_chars (b : WatBody) (ics : List (List Nat)) :
    (bWatText b (ics.map (List.map (dItem b.t)))).toList = fcharsOf (bAllPieces b ics) := by
  rw [bWatText, toList_join_map, bWatLines]
  simp only [List.flatMap_append, DWatLex.type_chars, DWatLex.head_chars, List.flatMap_map,
    chunk_chars,
    line_chars]
  simp [bAllPieces, fcharsOf, FPiece.chars, Wat.Line.render, List.flatMap_assoc]

theorem bAllPieces_wf (b : WatBody) (ics : List (List Nat)) (hne : ∀ c ∈ ics, c ≠ [])
    (hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20) : FWF (bAllPieces b ics) = true := by
  unfold bAllPieces
  have hb : FWF ((b.B).flatMap fun ins => flinePieces (dWords ins)) = true :=
    FWF_flatMap _ _ fun ins hins =>
      ⟨flinePieces_wf _ (b.flat ins hins).ne
        fun w hw => fwordOK_of_plain ((b.flat ins hins).words w hw),
        by simp [flinePieces]⟩
  have hbne : ((b.B).flatMap fun ins => flinePieces (dWords ins)) ≠ [] := by
    obtain ⟨ins, hins⟩ := List.exists_mem_of_ne_nil _ (b.ne)
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    simpa [flinePieces] using h ins hins
  have hc : FWF (ics.flatMap (chunkPieces b.t)) = true :=
    FWF_flatMap _ _ fun c hc => ⟨chunkPieces_wf b.t c (hne c hc)
      (fun k hkc => localWord_ok k (hk c hc k hkc)), by simp [chunkPieces]⟩
  have htail : FWF (((b.B).flatMap fun ins => flinePieces (dWords ins)) ++
      [FPiece.rp, FPiece.nl]) = true := FWF_append _ _ hb rfl hbne
  have hth : FWF (dTypePieces b.t ++ dHeadPieces b.t) = true :=
    FWF_append _ _ (dTypePieces_wf _) (dHeadPieces_wf _) (by simp [dTypePieces])
  rw [List.append_assoc, List.append_assoc]
  refine FWF_append _ _ hth ?_ (by simp [dTypePieces])
  by_cases hic : ics.flatMap (chunkPieces b.t) = []
  · rw [hic, List.nil_append]; exact htail
  · exact FWF_append _ _ hc htail hic

theorem bfn_toks (b : WatBody) :
    toks (bFnTree b) = .lp :: (elemToks (dFnHead b.t) ++
      (elemToks ((List.range b.nl).map (fun j => dLocalTree b.t (2 + j))) ++
        (elemToks b.T ++ [.rp]))) := by
  rw [bFnTree, toks_listOf, elemToks_append, elemToks_append]
  simp

theorem ball_toks (b : WatBody) (ics : List (List Nat))
    (hflat : ics.flatten = (List.range b.nl).map (2 + ·)) :
    ftoksOf (bAllPieces b ics) = elemToks [dTypeTree b.t, bFnTree b] := by
  have he : elemToks [dTypeTree b.t, bFnTree b] = toks (dTypeTree b.t) ++ toks (bFnTree b) := by
    simp [elemToks]
  rw [he, bfn_toks]
  simp only [bAllPieces, ftoksOf_append, dType_toks, dHead_toks, chunks_toks, hflat, dbody_toks,
    List.map_map, b.toks]
  simp [ftoksOf, FPiece.toks, Function.comp_def]

theorem blex_text (b : WatBody) (ics : List (List Nat))
    (hflat : ics.flatten = (List.range b.nl).map (2 + ·)) (hne : ∀ c ∈ ics, c ≠ []) :
    lexGoFull .core3 ((bWatText b (ics.map (List.map (dItem b.t)))).toList.length + 1)
      (bWatText b (ics.map (List.map (dItem b.t)))).toList =
      some (elemToks [dTypeTree b.t, bFnTree b]) := by
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20 := by
    intro c hc k hkc
    have hm : k ∈ ics.flatten := List.mem_flatten.mpr ⟨c, hc, hkc⟩
    rw [hflat] at hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hj
    have := b.bounded
    have := DWatLayout.pow32_le
    omega
  have h := lexFull_pieces (bAllPieces b ics) (bAllPieces_wf b ics hne hk) [] [] 1 hnil
  rw [btext_chars]
  have := h ((fcharsOf (bAllPieces b ics)).length + 1) (by omega)
  simpa [ball_toks b ics hflat] using this

theorem bproper_fn (b : WatBody) :
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper (bFnTree b) := by
  refine .list ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [dFnHead, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .atom _
      · exact .atom _
      all_goals
        refine .list ?_
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> exact .atom _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      refine .list ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact .atom _
  · obtain ⟨a, rfl⟩ := b.atoms x hx
    exact .atom _

theorem bbracket_trees (b : WatBody) :
    bracketExec? (elemToks [dTypeTree b.t, bFnTree b]) = some (bDoc b) := by
  have hp : ∀ x ∈ [dTypeTree b.t, bFnTree b],
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact proper_type _
    · exact bproper_fn b
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [dTypeTree b.t, bFnTree b]).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the declared-local text, for every chunking.** -/
theorem sexpWatFullExec_bWatText (b : WatBody) (chunks : List (List String))
    (hflat : chunks.flatten = bLocalItems b) (hne : ∀ c ∈ chunks, c ≠ []) :
    sexpWatFullExec? .core3 (bWatText b chunks) = some (bDoc b) := by
  obtain ⟨ics, hif, rfl, hine⟩ := chunks_of_map (dItem b.t) chunks _
    (by rw [hflat, bLocalItems_eq]) hne
  have hl := blex_text b ics hif hine
  have hb := bbracket_trees b
  have hfull : sexpWat .core3 (bWatText b (ics.map (List.map (dItem b.t)))) (bDoc b) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hl, bracketExec?_sound hb⟩
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (bWatText b (ics.map (List.map (dItem b.t)))) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
  | none =>
    simp only [hl, Option.bind_some, hb]

/-- **The same for whatever text the native printer returns on `bLowered b`.** -/
theorem sexpWatFullExec_renderModule_bLowered (b : WatBody) {s : String}
    (hs : Wat.renderModule .plain (bLowered b) = .ok s) :
    sexpWatFullExec? .core3 s = some (bDoc b) := by
  obtain ⟨chunks, hflat, hne, hr⟩ := renderModule_bLowered b
  rw [hr, Except.ok.injEq] at hs
  subst hs
  exact sexpWatFullExec_bWatText b chunks hflat hne

/-! ## The module -/

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule
  (dNames headed_local local_d flat_singletons dNames_two_add dTypeCtx dCtx field_dType hint_dType
    concat_dCtx functionType_dCtx dCtx_ok distinct_dNames localName_zero localName_one)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField (list_listOf)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule
  (mapCertified_map append_implicit_nil mapCertified_cons orderedAfter_of_noImport)

theorem localNames_eq (n : Nat) : localNames n = dNames n := rfl

/-- The declared locals' trees. -/
def bLocalTrees (b : WatBody) : List SExp := (List.range b.nl).map fun j => dLocalTree b.t (2 + j)

/-- The function field's header. -/
def bFuncHeader (b : WatBody) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str "run".toUTF8.data.toList)]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]),
    [listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord b.t))],
      listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)),
        .atom (.sym (typeWord b.t))]],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord b.t))]], bLocalTrees b, b.T⟩

theorem bFnTree_eq (b : WatBody) : bFnTree b = listOf (dFnHead b.t ++ bLocalTrees b ++ b.T) := by
  rfl

/-- Before the locals, a keyword other than `local` heads nothing in `locals ++ body`. -/
theorem btakeWhile_LB (b : WatBody) (kw : String) (hkw : kw ≠ "local") :
    (bLocalTrees b ++ b.T).takeWhile (Source.headed kw) = [] := by
  cases hL : bLocalTrees b with
  | cons x xs =>
    have : x ∈ bLocalTrees b := by rw [hL]; simp
    simp only [bLocalTrees, List.mem_map] at this
    obtain ⟨j, -, rfl⟩ := this
    simp [headed_local, Ne.symm hkw]
  | nil =>
    simp only [List.nil_append]
    cases hB : b.T with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, rfl⟩ := b.atoms y (by rw [hB]; simp)
      simp [Source.headed, toList?]

theorem btakeWhile_local (b : WatBody) :
    (bLocalTrees b ++ b.T).takeWhile (Source.headed "local") = bLocalTrees b := by
  rw [List.takeWhile_append_of_pos (fun x hx => by
    simp only [bLocalTrees, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [headed_local])]
  cases hB : b.T with
  | nil => simp
  | cons y ys =>
    obtain ⟨a, rfl⟩ := b.atoms y (by rw [hB]; simp)
    simp [Source.headed, toList?]

theorem header_b (b : WatBody) :
    Source.header? "func" (bFnTree b) = some (bFuncHeader b) := by
  rw [bFnTree_eq, Source.header?, toList?_listOf]
  have h1 := btakeWhile_LB b "result" (by decide)
  have h2 := btakeWhile_local b
  simp [-listOf_cons, dFnHead, Source.stripId, Source.headed, toList?_listOf, h1, h2,
    bFuncHeader]
  rw [show 3 + (bLocalTrees b).length = (bLocalTrees b).length + 1 + 1 + 1 by omega]
  simp

theorem bLocalsOut_length (b : WatBody) :
    (((List.range b.nl).map fun j => [((.num (.int b.t) : Wasm.ValType),
      some (Convert.localName (2 + j)))]).flatten).length < 2 ^ 32 := by
  have := b.bounded
  rw [flat_singletons (fun j => ((.num (.int b.t) : Wasm.ValType),
    some (Convert.localName (2 + j))))]
  simp; omega

theorem locals_b (I : IdCtx) (b : WatBody) :
    (Source.concat? (Source.local? I) (bLocalTrees b)).map Subtype.val =
      some ((List.range b.nl).map fun j => ((.num (.int b.t) : Wasm.ValType),
        some (Convert.localName (2 + j)))) := by
  have hm := mapCertified_map (Source.local? I) (fun j => dLocalTree b.t (2 + j))
    (fun j => [((.num (.int b.t) : Wasm.ValType), some (Convert.localName (2 + j)))])
    (List.range b.nl)
    (fun j _ => local_d I b.t (2 + j))
  obtain ⟨⟨_, pa⟩, ha, hv⟩ := Option.map_eq_some_iff.mp hm
  change _ = _ at hv
  subst hv
  have hl := bLocalsOut_length b
  simp only [Source.concat?, bLocalTrees, ha, Option.bind_eq_bind, Option.bind_some, hl,
    dite_true, Option.map_some]
  rw [flat_singletons]

theorem params_b (I : IdCtx) (b : WatBody) :
    (Source.concat? (Source.param? I) (bFuncHeader b).params).map Subtype.val =
      some [(.num (.int b.t), some "x_0"), (.num (.int b.t), some "x_1")] := by
  simp only [bFuncHeader]
  rw [localName_zero, localName_one]
  cases b.t <;> rfl

theorem results_b (I : IdCtx) (b : WatBody) :
    (Source.concat? (Source.result? I) (bFuncHeader b).results).map Subtype.val =
      some [.num (.int b.t)] := by
  simp only [bFuncHeader]
  cases b.t <;> rfl

/-- **The numeric type use** `(type $t_0)` with the two named parameters and the result. -/
theorem typeUse_b (I : IdCtx) (ts : List (Option String)) (b : WatBody)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int b.t), .num (.int b.t)], [.num (.int b.t)]⟩) :
    (Source.typeUse? I (bFuncHeader b)).map (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (⟨⟨0, by decide⟩⟩, [some "x_0", some "x_1"], []) := by
  obtain ⟨⟨_, ps⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp (params_b I b)
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_b I b)
  have hi0 : (Source.index? (k := .type_) I.types (.atom (.id "t_0"))).map Subtype.val =
      some ⟨⟨0, by decide⟩⟩ := by rw [hT]; rfl
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  have hok : ({ locals := [some "x_0", some "x_1"] } : IdCtx).Ok := by decide
  have hF' : functionType? I { value := 0 } =
      some ⟨[.num (.int b.t), .num (.int b.t)], [.num (.int b.t)]⟩ := hF
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [bFuncHeader]
  simp only [list_listOf]
  simp [hi, hF', hok, Source.ensure]

/-- The function field's declarations: the function, then its export. -/
def bFnDecls (b : WatBody) : List Text.Core.Decl :=
  .func ⟨⟨⟨0, by decide⟩⟩, List.replicate b.nl (.num (.int b.t)), b.C⟩ ::
    Text.Core.selfExports ["run"]

/-- **The plain function field.** `Source.func?` reads the declared-local field as its
declarations. Source checks: the type names and type `0` of `I` (`hT`, `hF`), no enclosing
locals (`hL`), and the body context well formed (`hOk`). -/
theorem func_b (I : IdCtx) (ts : List (Option String)) (b : WatBody)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int b.t), .num (.int b.t)], [.num (.int b.t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := dNames (2 + b.nl) }).Ok) :
    (Source.func? I (bFnTree b)).map Subtype.val =
      some (bFnDecls b, { funcs := [some "f_0"] }, []) := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k "run")
  change _ = ["run"] at hnv
  subst hnv
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_b I ts b hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  obtain ⟨⟨_, pl⟩, hls, hlv⟩ := Option.map_eq_some_iff.mp (locals_b I b)
  change _ = (List.range b.nl).map (fun j => ((.num (.int b.t) : Wasm.ValType),
    some (Convert.localName (2 + j)))) at hlv
  subst hlv
  have hctx : [some "x_0", some "x_1"] ++ ((List.range b.nl).map (fun j =>
      ((.num (.int b.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd =
      dNames (2 + b.nl) := by
    rw [dNames_two_add]; simp [Function.comp_def]
  have hJL : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range b.nl).map (fun j =>
      ((.num (.int b.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd }).locals
      =
      dNames (2 + b.nl) := by
    change I.locals ++ _ = _
    rw [hL, hctx]; rfl
  have hOk' : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range b.nl).map (fun j =>
      ((.num (.int b.t) : Wasm.ValType),
        some (Convert.localName (2 + j))))).map Prod.snd }).Ok := by
    rw [hctx]; exact hOk
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp (b.read _ (by rw [hJL]; rfl))
  change v = b.C at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range b.nl).map (fun j =>
        ((.num (.int b.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd })
      (bFuncHeader b).body = some ⟨b.C, pd⟩ := hd
  have hnm' : Source.exports? (bFuncHeader b).exports = some ⟨["run"], pn⟩ := hnm
  have hls' : Source.concat? (Source.local? I) (bFuncHeader b).locals = some ⟨_, pl⟩ := hls
  have hx : bFnTree b = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (bFuncHeader b).name ++ (bFuncHeader b).exports ++
        (bFuncHeader b).typeSyntax ++ (bFuncHeader b).locals ++ (bFuncHeader b).body)) := by
    rw [bFnTree_eq]; rfl
  have hmap : ((List.range b.nl).map (fun j => ((.num (.int b.t) : Wasm.ValType),
      some (Convert.localName (2 + j))))).map Prod.fst = List.replicate b.nl (.num (.int b.t)) := by
    simp [Function.comp_def]
  simp only [Source.func?, header_b, Option.bind_eq_bind, Option.bind_some, hnm', htu, hls',
    hOk', dite_true]
  simp only [hd', hx, dite_true, Option.bind, Option.map]
  simp [bFnDecls, hmap, bFuncHeader]

theorem inlineImport_b (I : IdCtx) (b : WatBody) :
    Source.inlineImportField? I (bFnTree b) = none := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k "run")
  change _ = ["run"] at hnv
  subst hnv
  have hh := header_b b
  have hnm' : Source.exports? (bFuncHeader b).exports = some ⟨["run"], pn⟩ := hnm
  rw [bFnTree_eq] at hh ⊢
  simp only [dFnHead, List.cons_append, List.nil_append] at hh ⊢
  simp only [Source.inlineImportField?, toList?_listOf, Option.bind_eq_bind, Option.bind_some,
    hh, hnm']
  simp only [bFuncHeader]
  cases hB : b.T with
  | nil => rfl
  | cons y ys =>
    obtain ⟨a, rfl⟩ := b.atoms y (by rw [hB]; simp)
    rfl

/-- **The production dispatch.** `Source.field?` tries `inlineImportField?` (which fails), then
reads the field with the plain `func?`. -/
theorem field_bFn (I : IdCtx) (ts : List (Option String)) (b : WatBody)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int b.t), .num (.int b.t)], [.num (.int b.t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := dNames (2 + b.nl) }).Ok) :
    (Source.field? I (bFnTree b)).map Subtype.val =
      some (bFnDecls b, { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_b I ts b hT hF hL hOk)
  rw [Source.field?, inlineImport_b, Option.orElse_none, bFnTree_eq, toList?_listOf]
  rw [show dFnHead b.t ++ bLocalTrees b ++ b.T =
    .atom (.sym "func") :: ((dFnHead b.t).tail ++ bLocalTrees b ++ b.T) by simp [dFnHead]]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((dFnHead b.t).tail ++ bLocalTrees b ++ b.T)) =
    dFnHead b.t ++ bLocalTrees b ++ b.T by simp [dFnHead], ← bFnTree_eq, hp]
  simpa using hpv

open OpTreeWaxContext in
/-- **The hint pass** names the function `$f_0` and contributes no implicit types. -/
theorem hint_bFn (R : IdCtx) (b : WatBody) :
    Source.fieldHintAt R (bFnTree b) = ({ funcs := [some "f_0"] }, []) := by
  have hh := header_b b
  have hq := b.hints R
  rw [Source.fieldHintAt]
  rw [show toList? (bFnTree b) = some (dFnHead b.t ++ bLocalTrees b ++ b.T) by
    rw [bFnTree_eq, toList?_listOf]]
  simp only [dFnHead, List.cons_append]
  rw [hh]
  cases hB : b.T with
  | nil => simp [Source.signatureHeader, bFuncHeader, hB, Source.syntaxTypeHints,
      Source.syntaxTypeHintsFuel]
  | cons y ys =>
    obtain ⟨a, rfl⟩ := b.atoms y (by rw [hB]; simp)
    have hi : Source.headed "import" (.atom a) = false := rfl
    rw [hB] at hq
    simp only [Source.signatureHeader, bFuncHeader, hB, hi, Bool.false_eq_true, ite_false]
    simp [hq]

/-- What `field?` returns for both fields of the document. -/
def bOuts (b : WatBody) : List (List Decl × IdCtx × List Wasm.FuncType) :=
  [([.type (funcRec (treeFT b.t))], dTypeCtx b.t, []), (bFnDecls b, { funcs := [some "f_0"] }, [])]

theorem bCtx_locals_ok (b : WatBody) : (dCtx b.t ++ { locals := dNames (2 + b.nl) }).Ok := by
  have e : dCtx b.t ++ { locals := dNames (2 + b.nl) } =
      { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT b.t), 0)],
        funcs := [some "f_0"] ++ [], locals := [] ++ dNames (2 + b.nl) } := rfl
  rw [e, List.append_nil, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact distinct_dNames _
    | simp [Text.Distinct]

theorem fields_b (b : WatBody) :
    (Source.mapCertified (Source.field? (dCtx b.t)) [dTypeTree b.t, bFnTree b]).map
      Subtype.val = some (bOuts b) :=
  mapCertified_cons _ _ _ _ _ (field_dType _ b.t)
    (mapCertified_cons _ _ _ _ _ (field_bFn (dCtx b.t) [] b rfl (functionType_dCtx b.t) rfl
      (bCtx_locals_ok b)) rfl)

theorem provisional_b (b : WatBody) (R : IdCtx) :
    IdCtx.concat (([dTypeTree b.t, bFnTree b].map (Source.fieldHintAt R)).map Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat (([dTypeTree b.t, bFnTree b].map
        (Source.fieldHintAt R)).map Prod.fst)).typedefs
        (([dTypeTree b.t, bFnTree b].map (Source.fieldHintAt R)).flatMap Prod.snd)) =
      dCtx b.t := by
  simp only [List.map_cons, List.map_nil, hint_dType, hint_bFn, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [concat_dCtx]
  exact append_implicit_nil _

theorem refined_b (b : WatBody) :
    IdCtx.concat ((bOuts b).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((bOuts b).map (·.2.1))).typedefs
        ((bOuts b).flatMap (·.2.2))) = dCtx b.t := by
  simp only [bOuts, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [concat_dCtx]
  exact append_implicit_nil _

theorem decls_b (b : WatBody) :
    (bOuts b).flatMap (·.1) = .type (funcRec (treeFT b.t)) :: bFnDecls b := by
  simp [bOuts]

theorem ordered_b (b : WatBody) : Source.orderedAfter false ((bOuts b).flatMap (·.1)) = true := by
  rw [decls_b]
  apply orderedAfter_of_noImport
  intro d hd
  simp only [bFnDecls, selfExports, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rfl

theorem startCount_b (b : WatBody) : startCount ((bOuts b).flatMap (·.1)) ≤ 1 := by
  rw [decls_b]
  simp [startCount, bFnDecls, selfExports]

theorem outUses_b (b : WatBody) : (bOuts b).flatMap (·.2.2) = [] := rfl

theorem build_b (b : WatBody) :
    build (resolve ((bOuts b).flatMap (·.1))) [] = bCore b := by
  rw [decls_b]
  rfl

theorem moduleFields_b (b : WatBody) :
    (Source.moduleFields? (bDoc b)).map Subtype.val = some [dTypeTree b.t, bFnTree b] := by
  simp only [Source.moduleFields?, bDoc, doc, toList?_listOf, Option.bind_eq_bind,
    Option.bind_some]
  simp

open OpTreeWaxModule in
theorem bfields_of_eq (b : WatBody) (I : IdCtx) (xs : List SExp) (hI : I = dCtx b.t)
    (hxs : xs = [dTypeTree b.t, bFnTree b]) :
    (Source.mapCertified (Source.field? I) xs).map Subtype.val = some (bOuts b) := by
  subst hI hxs
  exact fields_b b

open OpTreeWaxModule in
/-- **`module?` on the declared-local document** reads it as exactly `bCore b`. -/
theorem module_b (b : WatBody) : (Source.module? (bDoc b)).map Subtype.val = some (bCore b) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_b b)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (bfields_of_eq b _ _ ?h1 ?f1)]
  case h1 => exact provisional_b b _
  case f1 => rfl
  rw [bind_of_val (bfields_of_eq b _ _ ?h2 ?f2)]
  case h2 => exact refined_b b
  case f2 => rfl
  split
  · split
    · split
      · split
        · simp only [Option.map_some, outUses_b]
          exact congrArg some (build_b b)
        · exact absurd (startCount_b b) ‹_›
      · exact absurd (ordered_b b) ‹_›
    · exact absurd (refined_b b ▸ dCtx_ok b.t) ‹_›
  · exact absurd rfl ‹_›

/-- The canonical parser rejects the document: it needs exactly one top-level `(module …)`. -/
theorem parseCanonical_b (p : CanonicalPolicy) (b : WatBody) :
    parseCanonicalWith? p (bDoc b) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [bDoc, doc, toList?_listOf]
  rfl

theorem parseSupported_b (b : WatBody) : parseSupported? (bDoc b) = some (bCore b) := by
  unfold parseSupported?
  rw [parseCanonical_b]
  simpa using module_b b

/-- **The whole read-back**: production `CoreWat.textCore` reads whatever text Wax's native
printer returns on `bLowered b` as exactly `bCore b`. -/
theorem textCore_renderModule_bLowered (b : WatBody) {s : String}
    (hs : Wat.renderModule .plain (bLowered b) = .ok s) :
    CoreWat.textCore s = some (bCore b) := by
  rw [CoreWat.textCore, sexpWatFullExec_renderModule_bLowered b hs, Option.bind_some]
  exact parseSupported_b b

/-! ## `DFn` as an instance -/

/-- The declared-local body as a `WatBody`. -/
def dBody (f : DFn) : WatBody where
  t := f.t
  nl := f.nl
  B := dTcode f
  T := DWatModule.dToks f
  C := DResolveP.dCode f
  bounded := f.bounded
  flat := DWatLayout.flatAt_dTcode f
  fixed := DWatLayout.bodyFixed_dTcode f
  ne := DWatLayout.dTcode_ne f
  toks := DWatModule.flatAtoms_dTcode f
  atoms := DWatModule.dToks_atoms f
  hints := fun R => OpTreeWaxContext.hints_quiet R _ _ (DWatModule.dToks_quiet f)
  read := fun I hI => DWatModule.dexpr I f hI

theorem bLowered_dBody (f : DFn) : bLowered (dBody f) = dLowered f := rfl

theorem bCore_dBody (f : DFn) : bCore (dBody f) = dMod f := by
  rw [DResolveP.dMod_eq]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat
