module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPreLayout
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxText

@[expose] public section

/-! # Proofs: Wax's native `.plain` layout of the declared-local model

* `fill_go_chunks` and `fill_chunks`: when every item is non-empty and fits at column `col`,
  production `Wat.fill` returns the `" "`-joined chunks of a regrouping of its items. Lines break
  only between items, never inside one.
* **Pre-layout.** `noIf_d`, `expandChecked_d`, `declareRefs_d` and `aliases_d`, composed as
  `preLayout_d`, leave `dLowered f` unchanged. Field by field this mirrors `KTreesWatLayout`;
  the locals' types go through `aliases_locals`, and the body through `bodyFixed_dTcode`.
* **Flat lines.** `local_word` (`$x_k` is a plain word of at most 23 characters, for
  `k < 10 ^ 20`), `flatAt_localSet`, and `flatAt_dTcode`: every body instruction is flat at
  depth `1`.
* **The layout.** `fieldLines_dtype`, `fieldLines_dfn` and `localItems_fit`, so
  `renderModule_dLowered`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout

open Silmaril.Wasm.Wax.Full
/-- `" "`-joined items. -/
abbrev J (c : List String) : String := " ".intercalate c

theorem J_append {c : List String} (hc : c ≠ []) (y : String) :
    J c ++ " " ++ y = J (c ++ [y]) := by
  simp only [J]
  rw [String.intercalate_append_of_ne_nil hc (by simp), String.intercalate_singleton]

theorem J_isEmpty {c : List String} (hne : ∀ y ∈ c, y ≠ "") : (J c).isEmpty = c.isEmpty := by
  cases c with
  | nil => simp [J]
  | cons a l =>
    have ha : a ≠ "" := hne a (by simp)
    have : (J (a :: l)).toList ≠ [] := by
      simp only [J, String.toList_intercalate, List.map_cons]
      cases l with
      | nil => simpa using ha
      | cons b l => simp [List.intercalate_cons_cons, ha]
    simpa [String.isEmpty_iff, ← String.toList_eq_nil_iff] using this

theorem fill_go_chunks (col : Nat) :
    ∀ (ys : List String) (ds : List (List String)) (c : List String),
      (∀ y ∈ c ++ ys, y ≠ "" ∧ col + y.length ≤ Wat.margin) → (∀ d ∈ ds, d ≠ []) →
      ∃ chunks : List (List String), Wat.fill.go col (ds.map J) (J c) ys = chunks.map J ∧
        chunks.flatten = ds.flatten ++ c ++ ys ∧ ∀ ch ∈ chunks, ch ≠ []
  | [], ds, c, hy, hds => by
    by_cases hc : c = []
    · subst hc; exact ⟨ds, by simp [Wat.fill.go, J], by simp, hds⟩
    · refine ⟨ds ++ [c], ?_, by simp, ?_⟩
      · have : (J c).isEmpty = false := by
          rw [J_isEmpty (fun y hy' => (hy y (by simp [hy'])).1)]; cases c <;> simp_all
        simp [Wat.fill.go, this]
      · intro ch h; simp at h; rcases h with h | rfl; exacts [hds ch h, hc]
  | y :: ys, ds, c, hy, hds => by
    have hyy := hy y (by simp)
    have hrest : ∀ z ∈ [y] ++ ys, z ≠ "" ∧ col + z.length ≤ Wat.margin :=
      fun z hz => hy z (by simp at hz ⊢; tauto)
    by_cases hc : c = []
    · subst hc
      obtain ⟨ch, h1, h2, h3⟩ := fill_go_chunks col ys ds [y] hrest hds
      refine ⟨ch, ?_, by simp [h2], h3⟩
      have hJ : J [y] = y := String.intercalate_singleton
      rw [Wat.fill.go]
      have he : ("" : String).isEmpty = true := rfl
      simp only [J, String.intercalate_nil, he, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true, hyy.2]
      rw [← hJ]; exact h1
    · have hne : (J c).isEmpty = false := by
        rw [J_isEmpty (fun z hz => (hy z (by simp [hz])).1)]; cases c <;> simp_all
      by_cases hfit : col + (J c).length + 1 + y.length ≤ Wat.margin
      · obtain ⟨ch, h1, h2, h3⟩ := fill_go_chunks col ys ds (c ++ [y])
          (fun z hz => hy z (by simp at hz ⊢; tauto)) hds
        refine ⟨ch, ?_, by simp [h2], h3⟩
        rw [Wat.fill.go]
        simp only [hne, Bool.not_false, Bool.true_and, decide_eq_true_eq, hfit, ite_true]
        rw [J_append hc]; exact h1
      · obtain ⟨ch, h1, h2, h3⟩ := fill_go_chunks col ys (ds ++ [c]) [y] hrest
          (fun d hd => by simp at hd; rcases hd with hd | rfl; exacts [hds d hd, hc])
        refine ⟨ch, ?_, by simp [h2], h3⟩
        have hJ : J [y] = y := String.intercalate_singleton
        rw [Wat.fill.go]
        simp only [hne, Bool.not_false, Bool.true_and, decide_eq_true_eq, hfit, ite_false,
          Bool.false_eq_true, hyy.2, ite_true]
        rw [← hJ, show ds.map J ++ [J c] = (ds ++ [c]).map J by simp]; exact h1

/-- **`fill` regroups its items** when each is non-empty and fits at `col`. -/
theorem fill_chunks (col : Nat) (xs : List String)
    (h : ∀ y ∈ xs, y ≠ "" ∧ col + y.length ≤ Wat.margin) :
    ∃ chunks : List (List String), Wat.fill col xs = chunks.map J ∧ chunks.flatten = xs ∧
      ∀ ch ∈ chunks, ch ≠ [] := by
  obtain ⟨ch, h1, h2, h3⟩ := fill_go_chunks col xs [] [] (by simpa using h) (by simp)
  exact ⟨ch, by simpa [Wat.fill, J] using h1, by simpa using h2, h3⟩

/-! ## Pre-layout: the type field -/

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Target.Text
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout
  (checkFields_ok mapM_singleton flatten_singletons forIn_fst funcRefs digits_id)

/-- The type field of `dLowered f`. -/
abbrev dTypeField (t : Silmaril.Wasm.IntType) : Text.ModuleField := .types (dTypeRec t)

/-- The function field of `dLowered f`. -/
abbrev dFnField (f : DFn) : Text.ModuleField :=
  .func (some "f_0") (dTypeUse f.t) (dLocals f) (dTcode f) ["run"] none

theorem dLowered_fields (f : DFn) : (dLowered f).fields = [dTypeField f.t, dFnField f] := rfl

theorem bodyFixed_dTcode (f : DFn) : BodyFixed (dTcode f) := by
  unfold dTcode
  refine bodyFixed_append ?_ (bodyFixed_localGet _)
  induction f.ws with
  | nil => exact bodyFixed_nil
  | cons w ws ih =>
    rw [List.flatMap_cons]
    exact bodyFixed_append (bodyFixed_append (bodyFixed_tcode _ _) (bodyFixed_localSet _)) ih

theorem aliases_locals (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    ∀ ls : List (Option String × Target.TValType), (∀ l ∈ ls, l.2 = tval t) →
      ls.mapM (fun (n, v) => do pure (n, ← Aliases.valType ds v)) = .ok ls
  | [], _ => rfl
  | l :: ls, h => by
    obtain ⟨n, v⟩ := l
    have hv : v = tval t := h (n, v) (by simp)
    subst hv
    have ih := aliases_locals t ds ls (fun l hl => h l (List.mem_cons_of_mem _ hl))
    cases t <;>
      simp_all [List.mapM_cons, Aliases.valType, Aliases.valTypeFuel, tval, bind, Except.bind,
        pure, Except.pure]

theorem dtype_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.field ds (dTypeField t) = .ok [dTypeField t] := by
  cases t <;>
    simp [dTypeField, dTypeRec, Aliases.field, Aliases.subType, Aliases.funcType,
      Aliases.valType, Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]

theorem typeUse_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.typeUse ds (dTypeUse t) = .ok (dTypeUse t) := by
  cases t <;>
    simp [dTypeUse, Aliases.typeUse, Aliases.funcType, Aliases.valType, Aliases.valTypeFuel,
      tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem dfn_aliases (f : DFn) (ds : Aliases.Defs) :
    Aliases.field ds (dFnField f) = .ok [dFnField f] := by
  have hb := (bodyFixed_dTcode f).aliases ds
  have hl := aliases_locals f.t ds (dLocals f) (by simp [dLocals])
  have ht := typeUse_aliases f.t ds
  simp only [bind, Except.bind, pure, Except.pure] at hl
  simp only [dFnField, Aliases.field, ht, hl, hb, bind, Except.bind, pure, Except.pure]

/-! ## Pre-layout: the module -/

theorem noIf_d (f : DFn) : (dLowered f).fields.any Wat.hasIfAnnotation = false := by
  rw [dLowered_fields]
  simp [(bodyFixed_dTcode f).ifFree]
  rfl

theorem expandChecked_d (f : DFn) :
    SugarExpand.expandChecked (dLowered f) = .ok (dLowered f) := by
  have hc : SugarExpand.check.checkFields (dLowered f).fields = .ok () := by
    rw [dLowered_fields]
    exact checkFields_ok _ (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rfl
      · exact (bodyFixed_dTcode f).check)
  have hm : (dLowered f).fields.map SugarExpand.field = (dLowered f).fields := by
    rw [dLowered_fields]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨rfl, by simp only [dFnField, SugarExpand.field, (bodyFixed_dTcode f).sugar]⟩
  simp only [SugarExpand.expandChecked, SugarExpand.check, hc, SugarExpand.expand, hm]
  rfl

theorem aliases_d (f : DFn) : Aliases.expand (dLowered f) = .ok (dLowered f) := by
  have hf : ∀ ds, (dLowered f).fields.mapM (Aliases.field ds) =
      .ok ((dLowered f).fields.map fun x => [x]) := by
    intro ds
    refine mapM_singleton _ _ ?_
    intro g hg
    rw [dLowered_fields] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact dtype_aliases f.t ds
    · exact dfn_aliases f ds
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure, flatten_singletons]

theorem funcRefs_d (f : DFn) : (dLowered f).fields.flatMap funcRefs = [] := by
  rw [dLowered_fields]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact (List.append_eq_nil_iff.mpr ⟨rfl, (bodyFixed_dTcode f).refFree⟩)

theorem declareRefs_d (f : DFn) : Resolve.declareRefs (dLowered f) = dLowered f := by
  unfold Resolve.declareRefs
  simp only [Id.run]
  split
  · rfl
  · generalize hX : (forIn (m := Id) (dLowered f).fields _ _) = X
    have h1 : X.1 = [] := by
      rw [← hX, forIn_fst funcRefs _ ?hF, funcRefs_d]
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

theorem preLayout_d (f : DFn) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (dLowered f)))) = .ok (dLowered f) := by
  rw [expandChecked_d]
  show Aliases.expand (Resolve.declareRefs (dLowered f)) = _
  rw [declareRefs_d, aliases_d]

/-! ## Flat lines, named locals included -/

theorem localName_chars (k : Nat) :
    (Convert.localName k).toList = ['x', '_'] ++ (toString k).toList := by
  simp only [Convert.localName, String.toList_append]; rfl

open Silmaril.Formats.SExpEncoding.Wat in
/-- A local `$x_k` is one plain word of at most 23 characters. -/
theorem local_word (k : Nat) (hk : k < 10 ^ 20) :
    PlainWord (Wat.idx (.id (Convert.localName k))) ∧
      (Wat.idx (.id (Convert.localName k))).length ≤ 23 := by
  have hall : ∀ c ∈ (Convert.localName k).toList, IsIdChar c := by
    rw [localName_chars]; intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact digits_id k c hc
  have hv : Escape.isValidIdentifier (Convert.localName k) = true := by
    simp only [Escape.isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨by rw [localName_chars]; simp, fun c hc => ?_⟩
    simp [Escape.isIdChar, hall c hc]
  have hlen := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.repr_length hk
  simp only [Wat.idx, Escape.idSpelling, hv, ↓reduceIte]
  refine ⟨⟨by simp, fun c hc => ?_⟩, ?_⟩
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; subst hc; decide
    · exact hall c hc
  · rw [← String.length_toList, String.toList_append, List.length_append, localName_chars]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 : "$".toList.length = 1 := rfl
    omega

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex (flatText_two) in
theorem flatAt_localSet (d : Nat) (x : TIdx) (hw : PlainWord (Wat.idx x))
    (hl : 2 * d + 10 + (Wat.idx x).length ≤ Wat.margin) :
    FlatAt d (.localSet x) (dWords (.localSet x)) where
  shape := rfl
  plain := by simp [Wat.plain, dWords, flatText_two, pure, Except.pure]
  ne := by simp [dWords]
  words := by
    simp only [dWords, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨by decide, by decide⟩
    · exact hw
  width := by
    simp only [dWords, flatText_two, String.length_append]
    have : ("local.set" : String).length = 9 := rfl
    have : (" " : String).length = 1 := rfl
    omega

theorem dWords_tcode (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, ∀ i ∈ e.tcode t, dWords i = straightWords i
  | .param _, i, hi => by
    simp only [OpTree.tcode, List.mem_singleton] at hi; subst hi; rfl
  | .bin _ a b, i, hi => by
    simp only [OpTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact dWords_tcode t a i hi
    · exact dWords_tcode t b i hi
    · rfl

theorem pow32_le : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide

/-- Every body instruction of `dLowered f` is flat at depth `1`. -/
theorem flatAt_dTcode (f : DFn) : ∀ i ∈ dTcode f, FlatAt 1 i (dWords i) := by
  have hloc : ∀ k, k < 2 + f.nl → PlainWord (Wat.idx (.id (Convert.localName k))) ∧
      (Wat.idx (.id (Convert.localName k))).length ≤ 23 :=
    fun k hk => local_word k (by have := f.bounded; have := pow32_le; omega)
  intro i hi
  simp only [dTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, -, hi⟩ | rfl
  · rcases hi with hi | rfl
    · rw [dWords_tcode f.t w.2 i hi]
      exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_optree 1
        (by omega) f.t w.2 i hi
    · have h := hloc w.1.val w.1.isLt
      exact flatAt_localSet 1 _ h.1 (by have := h.2; simp [Wat.margin]; omega)
  · have h := hloc f.r.val f.r.isLt
    exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_localGet 1 _ h.1
      (by have := h.2; simp [Wat.margin]; omega)

/-! ## The layout -/

theorem dTcode_ne (f : DFn) : dTcode f ≠ [] := by simp [dTcode]

theorem fieldLines_dtype (t : Silmaril.Wasm.IntType) :
    Wat.fieldLines .plain 0 (dTypeField t) = .ok (Wat.recLines 0 (dTypeRec t)) := rfl

theorem fieldLines_dfn (f : DFn) :
    Wat.fieldLines .plain 0 (dFnField f) = .ok (Wat.funcHeadLines 0 dHead
      (Wat.sigItems (dTypeUse f.t)) ++ Wat.fillLines 1 (dLocalItems f) ++
      (dTcode f).map (fun ins => (⟨1, flatText (dWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]) := by
  have hb : (dTcode f).isEmpty = false := by simpa using dTcode_ne f
  have hl := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.instrsLines_flat 1 dWords
    (dTcode f) (flatAt_dTcode f)
  simp only [Wat.fieldLines, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hl, bind, Except.bind, pure, Except.pure, dHead, dLocalItems, dTypeUse, Option.map_some,
    Option.getD_some, Option.map_none, Option.getD_none, List.append_nil]

/-- Every local item `(local $x_k T)` is non-empty and fits at column `2`. -/
theorem localItems_fit (f : DFn) :
    ∀ y ∈ dLocalItems f, y ≠ "" ∧ 2 + y.length ≤ Wat.margin := by
  intro y hy
  simp only [dLocalItems, dLocals, List.map_map, List.mem_map, List.mem_range,
    Function.comp] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  have hw := (local_word (2 + j) (by have := f.bounded; have := pow32_le; omega)).2
  have hv : (Wat.valType (tval f.t)).length = 3 := by cases f.t <;> rfl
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

/-- **The layout**: Wax's native printer renders `dLowered f` as `dWatText f chunks`, for a
chunking `chunks` of its local items into non-empty lines. -/
theorem renderModule_dLowered (f : DFn) :
    ∃ chunks : List (List String), chunks.flatten = dLocalItems f ∧
      (∀ ch ∈ chunks, ch ≠ []) ∧
      Wat.renderModule .plain (dLowered f) = .ok (dWatText f chunks) := by
  obtain ⟨chunks, hfill, hflat, hne⟩ := fill_chunks 2 (dLocalItems f) (localItems_fit f)
  refine ⟨chunks, hflat, hne, ?_⟩
  unfold Wat.renderModule
  simp only [noIf_d, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    expandChecked_d, declareRefs_d, aliases_d, bind, Except.bind, pure, Except.pure]
  rw [dLowered_fields]
  simp only [List.mapM_cons, List.mapM_nil, fieldLines_dtype, fieldLines_dfn, bind, Except.bind,
    pure, Except.pure, Except.map]
  have hfl : Wat.fillLines 1 (dLocalItems f) =
      chunks.map (fun c => (⟨1, " ".intercalate c⟩ : Wat.Line)) := by
    simp [Wat.fillLines, hfill, J]
  have hn : (dLowered f).name = none := rfl
  simp [hn, dWatText, dWatLines, hfl, List.flatten_cons, List.map_append]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout
