module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem toResult_eq_some_iff {e : Expr} {result : Result} :
    e.toResult = some result ↔ e = result.toExpr := by
  constructor
  · intro h
    cases e <;> cases h <;> rfl
  · rintro rfl
    cases result <;> rfl

theorem toValue_eq_some_iff {e : Expr} {value : Value} :
    e.toValue = some value ↔ e = .value value := by
  cases e <;> simp [Expr.toValue]

theorem args_are_values_iff {args : List Expr} :
    (∀ e ∈ args, ∃ value, e.toValue = some value) ↔
      ∃ values : List Value, args = values.map Expr.value := by
  constructor
  · induction args with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons e rest ih =>
      intro allValues
      obtain ⟨v, head⟩ := allValues e List.mem_cons_self
      obtain ⟨vs, tail⟩ := ih fun a mem => allValues a (List.mem_cons_of_mem _ mem)
      exact ⟨v :: vs, by rw [toValue_eq_some_iff.mp head, tail]; rfl⟩
  · rintro ⟨values, rfl⟩ e mem
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨v, rfl⟩

private theorem valid_mono {e : Expr} {scope wider : List String} {tagOk tagOk' : Tag → Prop}
    (vars : scope ⊆ wider) (tags : ∀ tag, tagOk tag → tagOk' tag)
    (input : e.Valid scope tagOk) : e.Valid wider tagOk' := by
  induction e using Expr.rec
    (motive_2 := fun es => ∀ {scope wider : List String}, scope ⊆ wider →
      Expr.listValid scope tagOk es → Expr.listValid wider tagOk' es)
    generalizing scope wider
  case nil => trivial
  case cons _ _ ihHead ihTail scope wider vars input =>
    exact ⟨ihHead vars input.1, ihTail vars input.2⟩
  all_goals simp only [Expr.Valid] at input ⊢
  case value => exact fun base tag mem => tags tag (input base tag mem)
  case var => exact vars input
  case place => exact tags _ input
  case letE binder _ _ ihRhs ihBody =>
    refine ⟨ihRhs vars input.1, ihBody ?_ input.2⟩
    cases binder with
    | anon => exact vars
    | named x => exact List.cons_subset_cons x vars
  case call | case | proj | conc | binOp | write =>
    rename_i ihLeft ihRight
    exact ⟨ihLeft vars input.1, ihRight vars input.2⟩
  all_goals
    rename_i ih
    exact ih vars input

private theorem tag_mono {tag : Tag} {nextTag nextTag' : Nat} (le : nextTag ≤ nextTag')
    (bounded : tag.Included nextTag) : tag.Included nextTag' := by
  cases tag with
  | untagged => trivial
  | tagged => exact Nat.lt_of_lt_of_le bounded le

theorem wf_mono {e : Expr} {scope : List String} {nextTag nextTag' : Nat}
    (le : nextTag ≤ nextTag') (wf : e.Wf scope nextTag) : e.Wf scope nextTag' :=
  valid_mono (fun _ h => h) (fun _ => tag_mono le) wf

theorem result_wf_iff {result : Result} {scope : List String} {nextTag : Nat} :
    result.toExpr.Wf scope nextTag ↔ result.Wf nextTag := by
  cases result <;> rfl

private theorem subst_valid {e : Expr} {name : String} {replacement : Result} {nextTag : Nat}
    {scope : List String} (replacementWf : replacement.Wf nextTag)
    (input : e.Wf (name :: scope) nextTag) : (e.subst name replacement).Wf scope nextTag := by
  unfold Expr.Wf at input ⊢
  induction e using Expr.rec
    (motive_2 := fun es => ∀ {scope}, Expr.listValid (name :: scope) (·.Included nextTag) es →
      Expr.listValid scope (·.Included nextTag) (Expr.substList name replacement es))
    generalizing scope
  case nil => trivial
  case cons _ _ ihHead ihTail scope input =>
    exact ⟨ihHead input.1, ihTail input.2⟩
  all_goals simp only [Expr.subst, Expr.Valid] at input ⊢
  case var x =>
    by_cases same : x = name
    · rw [ite_eq_left same]
      exact (result_wf_iff.mpr replacementWf : replacement.toExpr.Wf scope nextTag)
    · rw [ite_eq_right same, Expr.Valid]
      exact (List.mem_cons.mp input).resolve_left same
  case letE binder _ body ihRhs ihBody =>
    refine ⟨ihRhs input.1, ?_⟩
    cases binder with
    | anon => exact ihBody input.2
    | named x =>
      change Expr.Valid (x :: scope) _ (if x = name then body else _)
      by_cases same : x = name
      · subst x
        rw [ite_eq_left rfl]
        exact valid_mono (by intro y h; simpa [Binder.bind] using h) (fun _ h => h) input.2
      · rw [ite_eq_right same]
        apply ihBody (scope := x :: scope)
        exact valid_mono (by intro y h; simpa [Binder.bind, or_comm, or_left_comm] using h)
          (fun _ h => h) input.2
  case value | place => exact input
  case call | case | proj | conc | binOp | write =>
    rename_i ihLeft ihRight
    exact ⟨ihLeft input.1, ihRight input.2⟩
  all_goals
    rename_i ih
    exact ih input

theorem binder_subst_wf {binder : Binder} {replacement : Result} {body : Expr} {scope : List String}
    {nextTag : Nat} (replacementWf : replacement.Wf nextTag)
    (bodyWf : body.Wf (binder.bind scope) nextTag) : (binder.subst replacement body).Wf scope nextTag := by
  cases binder with
  | anon => exact bodyWf
  | named => exact subst_valid replacementWf bodyWf

theorem substArgs_wf {binders : List Binder} {values : List Value} {body result : Expr}
    {nextTag : Nat} (subst : Expr.substArgs binders values body = some result)
    (valuesWf : ∀ v ∈ values, ValueTagsIncluded v nextTag)
    (bodyWf : body.Wf (binders.foldr Binder.bind []) nextTag) : result.Wf [] nextTag := by
  induction binders generalizing values body with
  | nil =>
    cases values <;> cases subst
    exact bodyWf
  | cons binder rest ih =>
    cases values with
    | nil => cases subst
    | cons value values =>
      exact ih subst (fun v hv => valuesWf v (List.mem_cons_of_mem _ hv))
        (binder_subst_wf (valuesWf value List.mem_cons_self) bodyWf)

private theorem valid_of_mem {es : List Expr} {scope : List String} {tagOk : Tag → Prop}
    (wf : Expr.listValid scope tagOk es) {e : Expr} (member : e ∈ es) :
    e.Valid scope tagOk := by
  induction es with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact wf.1
    · exact ih wf.2 member

private theorem singleton_ptr_wf {scope : List String} {base : Location} {tag : Tag} {n : Nat}
    (bound : tag.Included n) : (Expr.value [.ptr base tag]).Wf scope n := by
  intro target t mem
  simp only [List.mem_singleton, Scalar.ptr.injEq] at mem
  exact mem.2 ▸ bound

private theorem singleton_int_wf (z : Int) (scope : List String) (n : Nat) :
    (Expr.value [.int z]).Wf scope n := by
  simp [Expr.Wf, Expr.Valid]

private theorem singleton_ptr_bound {scope : List String} {base : Location} {tag : Tag} {n : Nat}
    (wf : (Expr.value [.ptr base tag]).Wf scope n) : tag.Included n :=
  wf base tag List.mem_cons_self

private theorem pure_preserves_wf {fns : FunctionEnv} {heap : Heap} {redex result : Expr}
    {event : PureEvent} {scope : List String} {nextTag : Nat}
    (step : PureExprStep fns heap redex event result) (exprWf : redex.Wf scope nextTag)
    (functionsWf : fns.Wf nextTag) : result.Wf scope nextTag := by
  cases step with
  | binOp eval =>
    cases eval
    case offset => exact singleton_ptr_wf (singleton_ptr_bound exprWf.1)
    all_goals exact singleton_int_wf _ _ _
  | proj _ found =>
    intro target tag mem
    have eq := List.mem_singleton.mp mem
    exact exprWf.1 target tag (eq ▸ List.mem_of_getElem? found)
  | conc _ _ =>
    intro target tag mem
    rcases List.mem_append.mp mem with inLeft | inRight
    · exact exprWf.1 target tag inLeft
    · exact exprWf.2 target tag inRight
  | ref => exact singleton_ptr_wf exprWf
  | deref => exact singleton_ptr_bound (scope := scope) exprWf
  | letE =>
    exact binder_subst_wf (result_wf_iff.mp exprWf.1) exprWf.2
  | case _ found => exact valid_of_mem exprWf.2 (List.mem_of_getElem? found)
  | call lookup subst =>
    have body := substArgs_wf subst
      (fun v mem => valid_of_mem exprWf.2 (List.mem_map_of_mem mem))
      (functionsWf _ _ lookup)
    exact valid_mono (by simp) (fun _ h => h) body

theorem head_preserves_state_wf {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) (wf : before.Wf) :
    after.Wf := by
  cases step with
  | pure => exact wf
  | memory step => exact step.preserves_wf wf

private theorem retag_nextTag_le {before : State} {base parent pointer ty kind call tag stacks counter}
    (retag : retagTyped before.memory.stacks before.nextTag before.calls call base parent kind pointer ty =
      some (tag, stacks, counter)) : before.nextTag ≤ counter := by
  have spec := retagTyped_eq_some_iff.mp retag
  cases plan : retagPlan before.nextTag call kind pointer with
  | none => simp_all
  | some planData =>
    obtain ⟨_, _, _⟩ := planData
    by_cases zero : ty.size = 0 <;> simp_all

theorem nextTag_le {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) :
    before.nextTag ≤ after.nextTag := by
  cases step with
  | pure => exact Nat.le_refl _
  | memory step =>
    cases step with
    | alloc step => cases step; exact Nat.le_succ _
    | initCall _ step => cases step; exact Nat.le_refl _
    | endCall step => cases step; exact Nat.le_refl _
    | copy | write | free => exact Nat.le_refl _
    | retag _ retag => exact retag_nextTag_le retag

private theorem memory_preserves_expr_wf {before after : State} {redex result : HeadExpr Expr}
    {event : HeadEvent} {scope : List String} (step : MemoryHeadStep before redex event after result)
    (wf : redex.toExpr.Wf scope before.nextTag) : result.toExpr.Wf scope after.nextTag := by
  cases step with
  | alloc step => cases step; exact Nat.lt_succ_self _
  | initCall _ step => cases step; exact wf
  | endCall step => cases step; exact wf
  | copy _ _ bound => exact bound
  | write | free => simp [HeadExpr.toExpr, Expr.Wf, Expr.Valid]
  | retag top retag =>
    have bound := MemoryHeadStep.retag_result_included
      (Body := Expr) (.retag top retag) (singleton_ptr_bound (scope := scope) wf)
    exact singleton_ptr_wf bound

theorem head_preserves_wf {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} {scope : List String} (step : HeadStep fns before redex event after result)
    (stateWf : before.Wf) (exprWf : redex.Wf scope before.nextTag)
    (functionsWf : fns.Wf before.nextTag) :
    after.Wf ∧ result.Wf scope after.nextTag ∧ fns.Wf after.nextTag := by
  refine ⟨head_preserves_state_wf step stateWf, ?_, fun name fn lookup =>
    wf_mono (nextTag_le step) (functionsWf name fn lookup)⟩
  cases step with
  | pure step => exact pure_preserves_wf step exprWf functionsWf
  | memory step => exact memory_preserves_expr_wf step exprWf

theorem head_toResult_eq_none {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) :
    redex.toResult = none := by
  cases step with
  | pure step => cases step <;> rfl
  | memory step => cases step <;> rfl

theorem head_memory_iff {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : HeadEvent} :
    HeadStep fns before redex (.memory event) after result ↔
      ∃ r s : HeadExpr Expr, MemoryHeadStep before r event after s ∧
        redex = r.toExpr ∧ result = s.toExpr := by
  constructor
  · intro h
    cases h with
    | memory step => exact ⟨_, _, step, rfl, rfl⟩
  · rintro ⟨_, _, step, rfl, rfl⟩
    exact .memory step

theorem head_copy_iff {fns : FunctionEnv} {before after : State} {base tag ty value}
    {result : Expr} (wf : before.Wf) :
    HeadStep fns before (.copy (.place base tag ty))
        (.memory (.copy base tag ty value)) after result ↔
      result = .value value ∧
        ∃ memory, copyRange before.memory base ty.size tag before.calls = some (value, memory) ∧
          after = { before with memory } := by
  constructor
  · intro h
    obtain ⟨r, s, step, _, rfl⟩ := head_memory_iff.mp h
    have shape : r = .copy base tag ty := by cases step; rfl
    subst r
    obtain ⟨rfl, _, run⟩ := MemoryHeadStep.copy_iff.mp step
    exact ⟨rfl, run⟩
  · rintro ⟨rfl, memory, run, rfl⟩
    have bound := readMem_tagsIncluded wf (copyRange_eq_some_iff.mp run).1
    exact .memory (MemoryHeadStep.copy_iff.mpr ⟨rfl, bound, memory, run, rfl⟩)

theorem head_write_iff {fns : FunctionEnv} {before after : State} {base tag ty value}
    {result : Expr} {scope : List String}
    (wf : (Expr.write (.place base tag ty) (.value value)).Wf scope before.nextTag) :
    HeadStep fns before (.write (.place base tag ty) (.value value))
        (.memory (.write base tag ty value)) after result ↔
      result = .value [.poison] ∧
        ∃ memory, writeRange before.memory base ty.size tag before.calls value = some memory ∧
          after = { before with memory } := by
  constructor
  · intro h
    obtain ⟨r, s, step, _, rfl⟩ := head_memory_iff.mp h
    have shape : r = .write base tag ty value := by cases step; rfl
    subst r
    obtain ⟨rfl, _, run⟩ := MemoryHeadStep.write_iff.mp step
    exact ⟨rfl, run⟩
  · rintro ⟨rfl, run⟩
    exact .memory (MemoryHeadStep.write_iff.mpr ⟨rfl, wf.2, run⟩)

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
