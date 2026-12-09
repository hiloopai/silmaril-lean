module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex

@[expose] public section

/-! # Proofs: Wax's native printer on `multiLowered fs`

* **Pre-layout.** The pre-layout passes of `renderModule .plain` leave every field of
  `multiLowered fs` unchanged (`preLayout_multi`). The type fields are `KTreesWatLayout`'s. A
  function field is fixed when its body is `BodyFixed` and its declared locals all have its width
  (`aliases_locals`).
* **Layout** (`renderModule_multi`). With every body flat at depth `1` and non-empty, the printer
  returns `multiWatText fs`. The declared locals are laid out by the printer's own
  `Wat.fillLines 1`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLayout

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout
  (ktype_check ktype_sugar ktype_aliases checkFields_ok mapM_singleton flatten_singletons
    forIn_fst funcRefs)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout (aliases_locals)

/-! ## The function fields -/

theorem mfn_noIf (i : Nat) (f : MFn) (name : String) (hx : BodyFixed f.body) :
    Wat.hasIfAnnotation (mfnLowered i f name) = false :=
  hx.ifFree _ _ _ _ _

theorem mfn_check (i : Nat) (f : MFn) (name : String) (hx : BodyFixed f.body) :
    SugarExpand.check.checkField (mfnLowered i f name) = .ok () :=
  hx.check

theorem mfn_sugar (i : Nat) (f : MFn) (name : String) (hx : BodyFixed f.body) :
    SugarExpand.field (mfnLowered i f name) = mfnLowered i f name := by
  simp only [mfnLowered, SugarExpand.field, hx.sugar]

theorem mfn_aliases (i : Nat) (f : MFn) (name : String) (hx : BodyFixed f.body)
    (ds : Aliases.Defs) : Aliases.field ds (mfnLowered i f name) = .ok [mfnLowered i f name] := by
  have hb := hx.aliases ds
  have hl := aliases_locals f.t ds (locLocals f.t f.nl) (by simp [locLocals])
  simp only [bind, Except.bind, pure, Except.pure] at hl
  obtain ⟨t, nl, body⟩ := f
  cases t <;>
    simp_all [mfnLowered, Aliases.field, Aliases.typeUse, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-! ## The field list -/

/-- What pre-layout needs of every function: a `BodyFixed` body. -/
abbrev Fixed (fs : List (String × MFn)) : Prop := ∀ p ∈ fs, BodyFixed p.2.body

/-- Every field of `multiLowered fs` is a type field or a function field of `fs`. -/
theorem mem_fields {fs : List (String × MFn)} {f : Text.ModuleField}
    (h : f ∈ (multiLowered fs).fields) :
    (∃ t, f = ktypeField t) ∨
      ∃ (i : Nat) (q : String × MFn), q ∈ fs ∧ f = mfnLowered i q.2 q.1 := by
  simp only [multiLowered, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | ⟨⟨q, i⟩, hq, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨i, q, List.fst_mem_of_mem_zipIdx hq, rfl⟩

theorem noIf_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    (multiLowered fs).fields.any Wat.hasIfAnnotation = false := by
  rw [List.any_eq_false]
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, hq, rfl⟩
  · cases t <;> decide
  · simp [mfn_noIf i q.2 q.1 (hx q hq)]

theorem expandChecked_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    SugarExpand.expandChecked (multiLowered fs) = .ok (multiLowered fs) := by
  have hc := checkFields_ok (multiLowered fs).fields (by
    intro f hf
    rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact ktype_check t
    · exact mfn_check i q.2 q.1 (hx q hq))
  have hm : (multiLowered fs).fields.map SugarExpand.field = (multiLowered fs).fields := by
    conv => rhs; rw [← List.map_id (multiLowered fs).fields]
    refine List.map_congr_left fun f hf => ?_
    rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact ktype_sugar t
    · exact mfn_sugar i q.2 q.1 (hx q hq)
  simp only [SugarExpand.expandChecked, SugarExpand.check, hc, SugarExpand.expand, hm]
  rfl

theorem aliases_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    Aliases.expand (multiLowered fs) = .ok (multiLowered fs) := by
  have hf : ∀ ds, (multiLowered fs).fields.mapM (Aliases.field ds) =
      .ok ((multiLowered fs).fields.map fun x => [x]) := by
    intro ds
    refine mapM_singleton _ _ fun f hf => ?_
    rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact ktype_aliases t ds
    · exact mfn_aliases i q.2 q.1 (hx q hq) ds
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure, flatten_singletons]

theorem funcRefs_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    (multiLowered fs).fields.flatMap funcRefs = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  rcases mem_fields hf with ⟨t, rfl⟩ | ⟨i, q, hq, rfl⟩
  · rfl
  · exact (hx q hq).refFree

theorem declareRefs_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    Resolve.declareRefs (multiLowered fs) = multiLowered fs := by
  unfold Resolve.declareRefs
  simp only [Id.run]
  split
  · rfl
  · generalize hX : (forIn (m := Id) (multiLowered fs).fields _ _) = X
    have h1 : X.1 = [] := by
      rw [← hX, forIn_fst funcRefs _ ?hF, funcRefs_multi hx]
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

/-- The whole pre-layout stage of `renderModule .plain` on `multiLowered fs`. -/
theorem preLayout_multi {fs : List (String × MFn)} (hx : Fixed fs) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (multiLowered fs)))) = .ok (multiLowered fs) := by
  rw [expandChecked_multi hx]
  show Aliases.expand (Resolve.declareRefs (multiLowered fs)) = _
  rw [declareRefs_multi hx, aliases_multi hx]

/-! ## The layout -/

theorem fieldLines_mfn (i : Nat) (f : MFn) (name : String)
    (h : ∀ ins ∈ f.body, FlatAt 1 ins (mWords ins)) (hne : f.body ≠ []) :
    Wat.fieldLines .plain 0 (mfnLowered i f name) = .ok (mFnLines i f name) := by
  have hb : f.body.isEmpty = false := by simpa using hne
  have hl := FlatLineLex.instrsLines_flat 1 mWords f.body h
  simp only [mfnLowered, Wat.fieldLines, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hl, bind, Except.bind, pure, Except.pure, mFnLines, kTypeUse, mLocalItems, Option.map_none,
    Option.getD_none, List.append_nil, Option.map_some, Option.getD_some]

theorem mapM_fns (fs : List (String × MFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hne : ∀ p ∈ fs, p.2.body ≠ []) :
    ∀ k, ((fs.zipIdx k).map fun (p, i) => mfnLowered i p.2 p.1).mapM (Wat.fieldLines .plain 0) =
      .ok ((fs.zipIdx k).map fun (p, i) => mFnLines i p.2 p.1) := by
  induction fs with
  | nil => intro k; rfl
  | cons p fs ih =>
    intro k
    simp only [List.zipIdx_cons, List.map_cons, List.mapM_cons,
      fieldLines_mfn k p.2 p.1 (hf p (by simp)) (hne p (by simp)),
      ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hne q (List.mem_cons_of_mem _ hq)) (k + 1),
      bind, Except.bind, pure, Except.pure]

/-- **The layout**: Wax's native printer renders `multiLowered fs` as `multiWatText fs`. -/
theorem renderModule_multi (fs : List (String × MFn))
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hx : ∀ p ∈ fs, BodyFixed p.2.body) (hne : ∀ p ∈ fs, p.2.body ≠ []) :
    Wat.renderModule .plain (multiLowered fs) = .ok (multiWatText fs) := by
  unfold Wat.renderModule
  simp only [noIf_multi hx, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true,
    expandChecked_multi hx, declareRefs_multi hx, aliases_multi hx, bind, Except.bind,
    pure, Except.pure]
  have hm := mapM_fns fs hf hne 0
  have ht : ∀ t, Wat.fieldLines .plain 0 (ktypeField t) = .ok (kTypeLines t) := fun _ => rfl
  simp only [multiLowered, List.mapM_cons, ht, hm, bind, Except.bind, pure,
    Except.pure, Except.map]
  simp [multiWatText, multiWatLines, List.flatten_cons, List.flatMap, List.map_append]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLayout
