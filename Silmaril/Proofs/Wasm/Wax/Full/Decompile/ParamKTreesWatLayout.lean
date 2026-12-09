module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPreLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxText
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesModule

@[expose] public section

/-! # Proofs: the native printer's pre-layout passes fix `ktreesLowered fs` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Target

/-! ## Bodies -/

theorem bodyFixed_call (x : TIdx) : BodyFixed [.call x] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_ktcode {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, BodyFixed c.tcode
  | .param _ => bodyFixed_localGet _
  | .lit _ => bodyFixed_const _
  | .bin _ a b =>
    bodyFixed_append (bodyFixed_append (bodyFixed_ktcode a) (bodyFixed_ktcode b))
      (bodyFixed_binOp _)
  | .call _ a b =>
    bodyFixed_append (bodyFixed_append (bodyFixed_ktcode a) (bodyFixed_ktcode b))
      (bodyFixed_call _)

/-! ## The two type fields -/

theorem ktype_noIf (t : Silmaril.Wasm.IntType) : Wat.hasIfAnnotation (ktypeField t) = false := rfl

theorem ktype_check (t : Silmaril.Wasm.IntType) :
    SugarExpand.check.checkField (ktypeField t) = .ok () := rfl

theorem ktype_sugar (t : Silmaril.Wasm.IntType) : SugarExpand.field (ktypeField t) = ktypeField t :=
  rfl

theorem ktype_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.field ds (ktypeField t) = .ok [ktypeField t] := by
  cases t <;>
    simp [ktypeField, Aliases.field, Aliases.subType, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-! ## The function fields -/

theorem kfn_noIf (i : Nat) (f : KFn) (name : String) :
    Wat.hasIfAnnotation (kfnLowered i f name) = false :=
  (bodyFixed_ktcode f.2).ifFree _ _ _ _ _

theorem kfn_check (i : Nat) (f : KFn) (name : String) :
    SugarExpand.check.checkField (kfnLowered i f name) = .ok () :=
  (bodyFixed_ktcode f.2).check

theorem kfn_sugar (i : Nat) (f : KFn) (name : String) :
    SugarExpand.field (kfnLowered i f name) = kfnLowered i f name := by
  simp only [kfnLowered, SugarExpand.field, (bodyFixed_ktcode f.2).sugar]

theorem kfn_aliases (i : Nat) (f : KFn) (name : String) (ds : Aliases.Defs) :
    Aliases.field ds (kfnLowered i f name) = .ok [kfnLowered i f name] := by
  obtain ⟨t, c⟩ := f
  have hb := (bodyFixed_ktcode c).aliases ds
  cases t <;>
    simp [kfnLowered, Aliases.field, Aliases.typeUse, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, tval, hb, bind, Except.bind, pure, Except.pure, Functor.map,
      Except.map]

/-! ## Generic field lists -/

/-- Every field of `ktreesLowered fs` is a type field or a function field. -/
theorem mem_fields {fs : List (String × KFn)} {f : Text.ModuleField}
    (h : f ∈ (ktreesLowered fs).fields) :
    (∃ t, f = ktypeField t) ∨ ∃ (i : Nat) (q : String × KFn), f = kfnLowered i q.2 q.1 := by
  simp only [ktreesLowered, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | ⟨⟨q, i⟩, -, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨i, q, rfl⟩

theorem field_noIf {fs : List (String × KFn)} :
    ∀ f ∈ (ktreesLowered fs).fields, Wat.hasIfAnnotation f = false := by
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, rfl⟩
  · exact ktype_noIf t
  · exact kfn_noIf i q.2 q.1

theorem field_check {fs : List (String × KFn)} :
    ∀ f ∈ (ktreesLowered fs).fields, SugarExpand.check.checkField f = .ok () := by
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, rfl⟩
  · exact ktype_check t
  · exact kfn_check i q.2 q.1

theorem field_sugar {fs : List (String × KFn)} :
    ∀ f ∈ (ktreesLowered fs).fields, SugarExpand.field f = f := by
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, rfl⟩
  · exact ktype_sugar t
  · exact kfn_sugar i q.2 q.1

theorem field_aliases {fs : List (String × KFn)} (ds : Aliases.Defs) :
    ∀ f ∈ (ktreesLowered fs).fields, Aliases.field ds f = .ok [f] := by
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, rfl⟩
  · exact ktype_aliases t ds
  · exact kfn_aliases i q.2 q.1 ds

theorem checkFields_ok : ∀ fs : List Text.ModuleField,
    (∀ f ∈ fs, SugarExpand.check.checkField f = .ok ()) →
      SugarExpand.check.checkFields fs = .ok ()
  | [], _ => rfl
  | f :: fs, h => by
    simp only [SugarExpand.check.checkFields, h f (by simp), checkFields_ok fs
      (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    rfl

theorem mapM_singleton {α : Type} (g : α → Except String (List α)) :
    ∀ xs : List α, (∀ x ∈ xs, g x = .ok [x]) → xs.mapM g = .ok (xs.map fun x => [x])
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (by simp), mapM_singleton g xs
      (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.map_cons]
    rfl

theorem flatten_singletons {α : Type} (xs : List α) : (xs.map fun x => [x]).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-! ## The module -/

theorem noIf_ktrees (fs : List (String × KFn)) :
    (ktreesLowered fs).fields.any Wat.hasIfAnnotation = false := by
  rw [List.any_eq_false]
  intro f hf
  simp [field_noIf f hf]

theorem expandChecked_ktrees (fs : List (String × KFn)) :
    SugarExpand.expandChecked (ktreesLowered fs) = .ok (ktreesLowered fs) := by
  have hc := checkFields_ok _ (field_check (fs := fs))
  have hm : (ktreesLowered fs).fields.map SugarExpand.field = (ktreesLowered fs).fields := by
    conv => rhs; rw [← List.map_id (ktreesLowered fs).fields]
    exact List.map_congr_left (field_sugar (fs := fs))
  simp only [SugarExpand.expandChecked, SugarExpand.check, hc, SugarExpand.expand, hm]
  rfl

theorem aliases_ktrees (fs : List (String × KFn)) :
    Aliases.expand (ktreesLowered fs) = .ok (ktreesLowered fs) := by
  have hf : ∀ ds, (ktreesLowered fs).fields.mapM (Aliases.field ds) =
      .ok ((ktreesLowered fs).fields.map fun x => [x]) :=
    fun ds => mapM_singleton _ _ (field_aliases ds)
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure, flatten_singletons]

/-! ## `declareRefs` -/

theorem forIn_fst {α σ X : Type} (g : α → List X)
    (F : α → List X × σ → Id (ForInStep (List X × σ)))
    (hF : ∀ a s, ∃ s', F a s = ForInStep.yield (s.1 ++ g a, s')) :
    ∀ (L : List α) (s : List X × σ), (forIn L s F).1 = s.1 ++ L.flatMap g
  | [], s => by simp; rfl
  | a :: L, s => by
    obtain ⟨s', h⟩ := hF a s
    rw [List.forIn_cons, h]
    show (forIn L (s.1 ++ g a, s') F).1 = _
    rw [forIn_fst g F hF L]
    simp [List.flatMap_cons, List.append_assoc]

/-- The function bodies' `ref.func` targets, field by field. -/
def funcRefs : Text.ModuleField → List TIdx
  | .func _ _ _ is _ _ => Resolve.refFuncs is
  | _ => []

theorem funcRefs_ktrees (fs : List (String × KFn)) :
    (ktreesLowered fs).fields.flatMap funcRefs = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, rfl⟩
  · rfl
  · exact (bodyFixed_ktcode q.2.2).refFree

theorem declareRefs_ktrees (fs : List (String × KFn)) :
    Resolve.declareRefs (ktreesLowered fs) = ktreesLowered fs := by
  unfold Resolve.declareRefs
  simp only [Id.run]
  split
  · rfl
  · generalize hX : (forIn (m := Id) (ktreesLowered fs).fields _ _) = X
    have h1 : X.1 = [] := by
      rw [← hX, forIn_fst funcRefs _ ?hF, funcRefs_ktrees]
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

/-- The whole pre-layout stage of `renderModule .plain` on `ktreesLowered fs`. -/
theorem preLayout_ktrees (fs : List (String × KFn)) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (ktreesLowered fs)))) = .ok (ktreesLowered fs) := by
  rw [expandChecked_ktrees]
  show Aliases.expand (Resolve.declareRefs (ktreesLowered fs)) = _
  rw [declareRefs_ktrees, aliases_ktrees]

/-! ## Flat lines, named calls included -/

open Silmaril.Formats.SExpEncoding.Wat in
theorem digits_id (j : Nat) : ∀ c ∈ (toString j).toList, IsIdChar c := by
  intro c hc
  simp only [toString, Nat.toList_repr] at hc
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact Or.inl this

theorem funcName_chars (j : Nat) :
    (Convert.funcName j).toList = ['f', '_'] ++ (toString j).toList := by
  simp only [Convert.funcName, String.toList_append]; rfl

open Silmaril.Formats.SExpEncoding.Wat in
/-- A call target `$f_j` is one plain word of at most 23 characters. -/
theorem call_word (j : Nat) (hj : j < 10 ^ 20) :
    PlainWord (Wat.idx (.id (Convert.funcName j))) ∧
      (Wat.idx (.id (Convert.funcName j))).length ≤ 23 := by
  have hall : ∀ c ∈ (Convert.funcName j).toList, IsIdChar c := by
    rw [funcName_chars]; intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact digits_id j c hc
  have hv : Escape.isValidIdentifier (Convert.funcName j) = true := by
    simp only [Escape.isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨by rw [funcName_chars]; simp, fun c hc => ?_⟩
    simp [Escape.isIdChar, hall c hc]
  have hlen := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.repr_length hj
  simp only [Wat.idx, Escape.idSpelling, hv, ↓reduceIte]
  refine ⟨⟨by simp, fun c hc => ?_⟩, ?_⟩
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; subst hc; decide
    · exact hall c hc
  · rw [← String.length_toList, String.toList_append, List.length_append, funcName_chars]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 : "$".toList.length = 1 := rfl
    omega

theorem flatAt_call (d : Nat) (x : TIdx) (hw : PlainWord (Wat.idx x))
    (hl : 2 * d + 5 + (Wat.idx x).length ≤ Wat.margin) :
    FlatAt d (.call x) (kWords (.call x)) where
  shape := rfl
  plain := by simp [Wat.plain, kWords, FlatLineLex.flatText_two, pure, Except.pure]
  ne := by simp [kWords]
  words := by
    simp only [kWords, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨by decide, by decide⟩
    · exact hw
  width := by
    simp only [kWords, FlatLineLex.flatText_two, String.length_append]
    have : ("call" : String).length = 4 := rfl
    have : (" " : String).length = 1 := rfl
    omega

/-- Every instruction of a tree whose calls stay below `10 ^ 20` is flat at depth `1`. -/
theorem flatAt_ktcode {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) :
    ∀ c : KTree t, c.callsBelow n = true → ∀ i ∈ c.tcode, FlatAt 1 i (kWords i)
  | .param k, _, i, hi => by
    simp only [KTree.tcode, List.mem_singleton] at hi
    subst hi; exact FlatLineLex.flatAt_leaf 1 (by omega) k
  | .lit b, _, i, hi => by
    simp only [KTree.tcode, List.mem_singleton] at hi
    subst hi; exact FlatLineLex.flatAt_tconst 1 t b (by simp [Wat.margin])
  | .bin o a b, hc, i, hi => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatAt_ktcode n hn a hc.1 i hi
    · exact flatAt_ktcode n hn b hc.2 i hi
    · exact FlatLineLex.flatAt_op 1 (by omega) t o
  | .call j a b, hc, i, hi => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatAt_ktcode n hn a hc.1.2 i hi
    · exact flatAt_ktcode n hn b hc.2 i hi
    · have hw := call_word j (by omega)
      exact flatAt_call 1 _ hw.1 (by have := hw.2; simp [Wat.margin]; omega)

/-! ## The layout -/

theorem tcode_ne {t : Silmaril.Wasm.IntType} (c : KTree t) : c.tcode ≠ [] := by
  cases c <;> simp [KTree.tcode]

theorem fieldLines_ktype (t : Silmaril.Wasm.IntType) :
    Wat.fieldLines .plain 0 (ktypeField t) = .ok (kTypeLines t) := rfl

theorem fieldLines_kfn (i : Nat) (f : KFn) (name : String)
    (h : ∀ ins ∈ f.2.tcode, FlatAt 1 ins (kWords ins)) :
    Wat.fieldLines .plain 0 (kfnLowered i f name) = .ok (kFnLines i f name) := by
  have hb : f.2.tcode.isEmpty = false := by simpa using tcode_ne f.2
  have hl := FlatLineLex.instrsLines_flat 1 kWords f.2.tcode h
  simp only [kfnLowered, Wat.fieldLines, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hl, bind, Except.bind, pure, Except.pure, kFnLines, kTypeUse, Option.map_none, Option.getD_none,
    List.append_nil, List.map_nil]

theorem mapM_fns (fs : List (String × KFn)) (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode,
    FlatAt 1 ins (kWords ins)) :
    ∀ k, ((fs.zipIdx k).map fun (p, i) => kfnLowered i p.2 p.1).mapM (Wat.fieldLines .plain 0) =
      .ok ((fs.zipIdx k).map fun (p, i) => kFnLines i p.2 p.1) := by
  induction fs with
  | nil => intro k; rfl
  | cons p fs ih =>
    intro k
    simp only [List.zipIdx_cons, List.map_cons, List.mapM_cons,
      fieldLines_kfn k p.2 p.1 (hf p (by simp)),
      ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (k + 1), bind, Except.bind, pure,
      Except.pure]

/-- **The layout**: Wax's native printer renders `ktreesLowered fs` as `ktreesWatText fs`. -/
theorem renderModule_ktrees (fs : List (String × KFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode, FlatAt 1 ins (kWords ins)) :
    Wat.renderModule .plain (ktreesLowered fs) = .ok (ktreesWatText fs) := by
  unfold Wat.renderModule
  simp only [noIf_ktrees, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    expandChecked_ktrees, declareRefs_ktrees, aliases_ktrees, bind, Except.bind,
    pure, Except.pure]
  have hm := mapM_fns fs hf 0
  simp only [ktreesLowered, List.mapM_cons, fieldLines_ktype, hm, bind, Except.bind, pure,
    Except.pure, Except.map]
  simp [ktreesWatText, ktreesWatLines, List.flatten_cons, List.flatMap, List.map_append]

theorem flat_of_callsOk (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    ∀ p ∈ fs, ∀ ins ∈ p.2.2.tcode, FlatAt 1 ins (kWords ins) := by
  have h20 : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
  intro p hp
  exact flatAt_ktcode fs.length (by omega) p.2.2
    (KTreesModule.callsBelow_of_callsOk_fs fs hcalls p hp)

theorem renderModule_ktreesLowered (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Wat.renderModule .plain (ktreesLowered fs) = .ok (ktreesWatText fs) :=
  renderModule_ktrees fs (flat_of_callsOk fs hlen hcalls)

theorem compileWat_ktreesAst (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs) := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_ktreesAst fs hnd hcalls hd
  exact ⟨s, hr, by rw [hc, renderModule_ktreesLowered fs hlen hcalls]; rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout
