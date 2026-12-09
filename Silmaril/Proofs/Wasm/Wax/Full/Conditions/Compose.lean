module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

@[expose] public section

/-! # Proofs: partial `-D` evaluations compose

Proofs of the composition theorem of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. By
induction on `WellFormed`: an atom is decided by the first bindings that bind its
variable; `not` and `=`/`!=` between sub-conditions commute with the second pass
(`sec_neg`, `combine_true_right`); `all`/`any` go through pure views of the evaluator's
loops (`andWith`, `orWith`), where the second pass sees, for each conjunct the first pass
left open, exactly what the combined pass sees for the original conjunct. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Compose

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-! ## `lookupDefine` on concatenated bindings: the later list wins -/

theorem foldl_lookup (e : List (String × CondValue)) (x : String) (a : Option CondValue) :
    e.foldl (fun acc (k, v) => if k == x then some v else acc) a =
      match lookupDefine e x with | some v => some v | none => a := by
  induction e generalizing a with
  | nil => rfl
  | cons p e ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.foldl_cons, lookupDefine] at ih ⊢
    rw [ih, ih (if k == x then some v else none)]
    cases h : List.foldl (fun acc (x_1 : String × CondValue) =>
      match x_1 with | (k, v) => if (k == x) = true then some v else acc) none e with
    | some w => rfl
    | none => by_cases hk : k = x <;> simp [hk]

theorem lookupDefine_append (e₁ e₂ : List (String × CondValue)) (x : String) :
    lookupDefine (e₁ ++ e₂) x =
      match lookupDefine e₂ x with | some v => some v | none => lookupDefine e₁ x := by
  simp only [lookupDefine, List.foldl_append]
  exact foldl_lookup e₂ x _

/-! ## Pure views of the evaluator's `and` / `or` loops -/

/-- `evalAnd` with the conjuncts' results given by `f`. -/
def andWith (f : Cond → CondResult) : List Cond → List Cond → CondResult
  | acc, [] => match acc.reverse with | [] => .true_ | [x] => .residual x | xs => .residual (.and xs)
  | acc, c :: rest => match f c with
    | .false_ => .false_
    | .true_ => andWith f acc rest
    | .residual c' => andWith f (c' :: acc) rest

/-- `evalOr` with the disjuncts' results given by `f`. -/
def orWith (f : Cond → CondResult) : List Cond → List Cond → CondResult
  | acc, [] => match acc.reverse with | [] => .false_ | [x] => .residual x | xs => .residual (.or xs)
  | acc, c :: rest => match f c with
    | .true_ => .true_
    | .false_ => orWith f acc rest
    | .residual c' => orWith f (c' :: acc) rest

theorem evalAnd_with (e : List (String × CondValue)) (f : Cond → CondResult) (l : List Cond)
    (h : ∀ c ∈ l, ∀ d, (evalCondM e c).run d = pure (f c, d)) :
    ∀ acc d, (evalAnd e acc l).run d = pure (andWith f acc l, d) := by
  induction l with
  | nil =>
    intro acc d; simp only [evalAnd, andWith]
    generalize acc.reverse = r
    rcases r with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rfl
  | cons c l ih =>
    intro acc d
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    simp only [evalAnd, andWith, StateT.run_bind, h c (by simp) d, pure_bind]
    cases f c <;> simp [ih']

theorem evalOr_with (e : List (String × CondValue)) (f : Cond → CondResult) (l : List Cond)
    (h : ∀ c ∈ l, ∀ d, (evalCondM e c).run d = pure (f c, d)) :
    ∀ acc d, (evalOr e acc l).run d = pure (orWith f acc l, d) := by
  induction l with
  | nil =>
    intro acc d; simp only [evalOr, orWith]
    generalize acc.reverse = r
    rcases r with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rfl
  | cons c l ih =>
    intro acc d
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    simp only [evalOr, orWith, StateT.run_bind, h c (by simp) d, pure_bind]
    cases f c <;> simp [ih']

/-! ## The `and` / `or` loops after a first pass -/

def resOf : CondResult → Option Cond
  | .residual c => some c
  | _ => none

def foldAnd : List Cond → CondResult
  | [] => .true_
  | [x] => .residual x
  | xs => .residual (.and xs)

def foldOr : List Cond → CondResult
  | [] => .false_
  | [x] => .residual x
  | xs => .residual (.or xs)

theorem andWith_false (f : Cond → CondResult) (l : List Cond) (h : ∃ c ∈ l, f c = .false_) :
    ∀ acc, andWith f acc l = .false_ := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    intro acc
    simp only [andWith]
    by_cases hc : f c = .false_
    · simp [hc]
    · have h' : ∃ c ∈ l, f c = .false_ := by
        obtain ⟨c', hc', hf⟩ := h
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact absurd hf hc
        · exact ⟨c', hc', hf⟩
      cases hf : f c <;> simp_all

theorem orWith_true (f : Cond → CondResult) (l : List Cond) (h : ∃ c ∈ l, f c = .true_) :
    ∀ acc, orWith f acc l = .true_ := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    intro acc
    simp only [orWith]
    by_cases hc : f c = .true_
    · simp [hc]
    · have h' : ∃ c ∈ l, f c = .true_ := by
        obtain ⟨c', hc', hf⟩ := h
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact absurd hf hc
        · exact ⟨c', hc', hf⟩
      cases hf : f c <;> simp_all

theorem andWith_noFalse (f : Cond → CondResult) (l : List Cond) (h : ∀ c ∈ l, f c ≠ .false_) :
    ∀ acc, andWith f acc l = foldAnd (acc.reverse ++ l.filterMap (resOf ∘ f)) := by
  induction l with
  | nil =>
    intro acc
    simp only [andWith, List.filterMap_nil, List.append_nil]
    generalize acc.reverse = r
    rcases r with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rfl
  | cons c l ih =>
    intro acc
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    have hc := h c (by simp)
    simp only [andWith]
    cases hf : f c with
    | false_ => exact absurd hf hc
    | true_ => simp [ih', hf, resOf]
    | residual c' => simp [ih', hf, resOf]

theorem orWith_noTrue (f : Cond → CondResult) (l : List Cond) (h : ∀ c ∈ l, f c ≠ .true_) :
    ∀ acc, orWith f acc l = foldOr (acc.reverse ++ l.filterMap (resOf ∘ f)) := by
  induction l with
  | nil =>
    intro acc
    simp only [orWith, List.filterMap_nil, List.append_nil]
    generalize acc.reverse = r
    rcases r with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rfl
  | cons c l ih =>
    intro acc
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    have hc := h c (by simp)
    simp only [orWith]
    cases hf : f c with
    | true_ => exact absurd hf hc
    | false_ => simp [ih', hf, resOf]
    | residual c' => simp [ih', hf, resOf]

/-- The second pass sees, for each conjunct the first left open, what the combined pass
sees for the original conjunct. -/
theorem andWith_transfer (f₁ g f₂ : Cond → CondResult) (l : List Cond)
    (hT : ∀ c ∈ l, f₁ c = .true_ → g c = .true_)
    (hR : ∀ c ∈ l, ∀ c', f₁ c = .residual c' → g c = f₂ c')
    (hF : ∀ c ∈ l, f₁ c ≠ .false_) :
    ∀ acc, andWith g acc l = andWith f₂ acc (l.filterMap (resOf ∘ f₁)) := by
  induction l with
  | nil => intro acc; rfl
  | cons c l ih =>
    intro acc
    have ih' := ih (fun c' hc' => hT c' (by simp [hc'])) (fun c' hc' => hR c' (by simp [hc']))
      (fun c' hc' => hF c' (by simp [hc']))
    have hc := hF c (by simp)
    cases hf : f₁ c with
    | false_ => exact absurd hf hc
    | true_ =>
      have hg := hT c (by simp) hf
      simp [andWith, hg, ih', hf, resOf]
    | residual c' =>
      have hg := hR c (by simp) c' hf
      simp only [andWith, hg, List.filterMap_cons, Function.comp_apply, hf, resOf]
      cases f₂ c' <;> simp [ih']

theorem orWith_transfer (f₁ g f₂ : Cond → CondResult) (l : List Cond)
    (hF : ∀ c ∈ l, f₁ c = .false_ → g c = .false_)
    (hR : ∀ c ∈ l, ∀ c', f₁ c = .residual c' → g c = f₂ c')
    (hT : ∀ c ∈ l, f₁ c ≠ .true_) :
    ∀ acc, orWith g acc l = orWith f₂ acc (l.filterMap (resOf ∘ f₁)) := by
  induction l with
  | nil => intro acc; rfl
  | cons c l ih =>
    intro acc
    have ih' := ih (fun c' hc' => hF c' (by simp [hc'])) (fun c' hc' => hR c' (by simp [hc']))
      (fun c' hc' => hT c' (by simp [hc']))
    have hc := hT c (by simp)
    cases hf : f₁ c with
    | true_ => exact absurd hf hc
    | false_ =>
      have hg := hF c (by simp) hf
      simp [orWith, hg, ih', hf, resOf]
    | residual c' =>
      have hg := hR c (by simp) c' hf
      simp only [orWith, hg, List.filterMap_cons, Function.comp_apply, hf, resOf]
      cases f₂ c' <;> simp [ih']

theorem andWith_single (f : Cond → CondResult) (x : Cond) : andWith f [] [x] = f x := by
  simp only [andWith]; cases f x <;> rfl

theorem orWith_single (f : Cond → CondResult) (x : Cond) : orWith f [] [x] = f x := by
  simp only [orWith]; cases f x <;> rfl

/-! ## Composition of evaluations -/

section
variable (vs : Vars) (e₁ e₂ : List (String × CondValue))

/-- `e₂` binds no variable `e₁` binds. -/
def Disjoint : Prop := ∀ x, lookupDefine e₁ x ≠ none → lookupDefine e₂ x = none

/-- Every binding of a scanned variable has the variable's kind. -/
def Kinded (e : List (String × CondValue)) : Prop :=
  ∀ x i v, vs.lookup x = some i → lookupDefine e x = some v → kindOf v = i.kind

/-- What the second pass makes of the first pass's result `r₁`: the same constant, or, for a
residual condition, `r` by evaluating it under `e₂`. -/
def Sec (r₁ r : CondResult) : Prop :=
  match r₁ with
  | .residual c' => ∀ d, (evalCondM e₂ c').run d = pure (r, d)
  | r₁ => r = r₁

/-- The composition property of one condition. -/
def Q (c : Cond) : Prop :=
  ∃ r₁ r, (∀ d, (evalCondM e₁ c).run d = pure (r₁, d)) ∧
    (∀ d, (evalCondM (e₁ ++ e₂) c).run d = pure (r, d)) ∧ Sec e₂ r₁ r ∧
    ∀ c', r₁ = .residual c' → isLiteral c' = false

variable {vs e₁ e₂}

theorem look_left (hdis : Disjoint e₁ e₂) {x : String} {v : CondValue}
    (h : lookupDefine e₁ x = some v) : lookupDefine (e₁ ++ e₂) x = some v := by
  rw [lookupDefine_append, hdis x (by simp [h]), h]

theorem look_right {x : String} (h : lookupDefine e₁ x = none) :
    lookupDefine (e₁ ++ e₂) x = lookupDefine e₂ x := by
  rw [lookupDefine_append]; cases lookupDefine e₂ x <;> simp [h]

theorem sec_ofBool {b : Bool} {r : CondResult} : Sec e₂ (.ofBool b) r ↔ r = .ofBool b := by
  cases b <;> rfl

theorem ofBool_ne_residual {b : Bool} {c : Cond} : CondResult.ofBool b ≠ .residual c := by
  cases b <;> simp [CondResult.ofBool]

theorem not_run (e : List (String × CondValue)) (c : Cond) (r : CondResult)
    (h : ∀ d, (evalCondM e c).run d = pure (r, d)) :
    ∀ d, (evalCondM e (.not c)).run d = pure (r.neg, d) := by
  intro d
  simp only [evalCondM, StateT.run_bind, h d, pure_bind]
  cases r <;> rfl

theorem sec_neg {r₁ r : CondResult} (h : Sec e₂ r₁ r) : Sec e₂ r₁.neg r.neg := by
  cases r₁ with
  | true_ => simp only [Sec] at h; subst h; rfl
  | false_ => simp only [Sec] at h; subst h; rfl
  | residual c' => exact not_run e₂ c' r h

theorem combine_true_right (op : CmpOp) (x : CondResult) :
    combineBool op x .true_ = if op == .eq then x else x.neg := by
  cases x <;> cases op <;> rfl

theorem combine_false_right (op : CmpOp) (x : CondResult) :
    combineBool op x .false_ = if op == .eq then x.neg else x := by
  cases x <;> cases op <;> rfl

theorem neg_nonLit {r : CondResult} (h : ∀ c', r = .residual c' → isLiteral c' = false) :
    ∀ c', r.neg = .residual c' → isLiteral c' = false := by
  intro c' hc
  cases r with
  | true_ => cases hc
  | false_ => cases hc
  | residual x => cases hc; rfl

theorem compose (hdis : Disjoint e₁ e₂) (hk : Kinded vs (e₁ ++ e₂)) {c : Cond}
    (hc : WellFormed vs c) : Q e₁ e₂ c := by
  induction hc with
  | @var v i hl hki =>
    cases h1 : lookupDefine e₁ v.desc with
    | some val =>
      have hl' := look_left hdis h1
      have := hk _ _ _ hl hl'
      cases val with
      | bool b =>
        refine ⟨.ofBool b, .ofBool b, fun d => ?_, fun d => ?_, ?_, ?_⟩
        · simp [evalCondM, h1]
        · simp [evalCondM, hl']
        · cases b <;> rfl
        · intro c' h; cases b <;> cases h
      | _ => simp [kindOf, hki] at this
    | none =>
      have hr := look_right (e₂ := e₂) h1
      cases h2 : lookupDefine e₂ v.desc with
      | none =>
        refine ⟨.residual (.var v), .residual (.var v), fun d => ?_, fun d => ?_, ?_, ?_⟩
        · simp [evalCondM, h1]
        · simp [evalCondM, hr, h2]
        · intro d; simp [evalCondM, h2]
        · intro c' h; cases h; rfl
      | some val =>
        have := hk _ _ _ hl (hr.trans h2)
        cases val with
        | bool b =>
          refine ⟨.residual (.var v), .ofBool b, fun d => ?_, fun d => ?_, ?_, ?_⟩
          · simp [evalCondM, h1]
          · simp [evalCondM, hr, h2]
          · intro d; simp [evalCondM, h2]
          · intro c' h; cases h; rfl
        | _ => simp [kindOf, hki] at this

  | @verL op v x y z i hl hki hx =>
    cases h1 : lookupDefine e₁ v.desc with
    | some val =>
      have hl' := look_left hdis h1
      have := hk _ _ _ hl hl'
      cases val with
      | version a b c =>
        refine ⟨.ofBool (op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), .ofBool (op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl, fun c' h => absurd h ofBool_ne_residual⟩
        · simp [evalCondM, evalCmpLit, cmpVersion, h1]
        · simp [evalCondM, evalCmpLit, cmpVersion, hl']
      | _ => simp [kindOf, hki] at this
    | none =>
      have hr := look_right (e₂ := e₂) h1
      cases h2 : lookupDefine e₂ v.desc with
      | none =>
        refine ⟨.residual (.cmp op (.var v) (.version x y z)), .residual (.cmp op (.var v) (.version x y z)),
          fun d => ?_, fun d => ?_, fun d => ?_, fun c' h => ?_⟩
        · simp [evalCondM, evalCmpLit, cmpVersion, h1]
        · simp [evalCondM, evalCmpLit, cmpVersion, hr, h2]
        · simp [evalCondM, evalCmpLit, cmpVersion, h2]
        · cases h; rfl
      | some val =>
        have := hk _ _ _ hl (hr.trans h2)
        cases val with
        | version a b c =>
          refine ⟨.residual (.cmp op (.var v) (.version x y z)), .ofBool (op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), fun d => ?_, fun d => ?_,
            fun d => ?_, fun c' h => ?_⟩
          · simp [evalCondM, evalCmpLit, cmpVersion, h1]
          · simp [evalCondM, evalCmpLit, cmpVersion, hr, h2]
          · simp [evalCondM, evalCmpLit, cmpVersion, h2]
          · cases h; rfl
        | _ => simp [kindOf, hki] at this

  | @verR op v x y z i hl hki hx =>
    cases h1 : lookupDefine e₁ v.desc with
    | some val =>
      have hl' := look_left hdis h1
      have := hk _ _ _ hl hl'
      cases val with
      | version a b c =>
        refine ⟨.ofBool (op.swap.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), .ofBool (op.swap.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl, fun c' h => absurd h ofBool_ne_residual⟩
        · simp [evalCondM, evalCmpLit, cmpVersion, h1]
        · simp [evalCondM, evalCmpLit, cmpVersion, hl']
      | _ => simp [kindOf, hki] at this
    | none =>
      have hr := look_right (e₂ := e₂) h1
      cases h2 : lookupDefine e₂ v.desc with
      | none =>
        refine ⟨.residual (.cmp op (.version x y z) (.var v)), .residual (.cmp op (.version x y z) (.var v)),
          fun d => ?_, fun d => ?_, fun d => ?_, fun c' h => ?_⟩
        · simp [evalCondM, evalCmpLit, cmpVersion, h1]
        · simp [evalCondM, evalCmpLit, cmpVersion, hr, h2]
        · simp [evalCondM, evalCmpLit, cmpVersion, h2]
        · cases h; rfl
      | some val =>
        have := hk _ _ _ hl (hr.trans h2)
        cases val with
        | version a b c =>
          refine ⟨.residual (.cmp op (.version x y z) (.var v)), .ofBool (op.swap.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z))), fun d => ?_, fun d => ?_,
            fun d => ?_, fun c' h => ?_⟩
          · simp [evalCondM, evalCmpLit, cmpVersion, h1]
          · simp [evalCondM, evalCmpLit, cmpVersion, hr, h2]
          · simp [evalCondM, evalCmpLit, cmpVersion, h2]
          · cases h; rfl
        | _ => simp [kindOf, hki] at this

  | @strL op v s i hop hl hki hs =>
    cases h1 : lookupDefine e₁ v.desc with
    | some val =>
      have hl' := look_left hdis h1
      have := hk _ _ _ hl hl'
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · refine ⟨.ofBool (t == s.desc), .ofBool (t == s.desc), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl,
            fun c' h => absurd h ofBool_ne_residual⟩
          · simp [evalCondM, evalCmpLit, cmpString, h1]
          · simp [evalCondM, evalCmpLit, cmpString, hl']
        · refine ⟨.ofBool (t != s.desc), .ofBool (t != s.desc), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl,
            fun c' h => absurd h ofBool_ne_residual⟩
          · simp [evalCondM, evalCmpLit, cmpString, h1]
          · simp [evalCondM, evalCmpLit, cmpString, hl']
      | _ => simp [kindOf, hki] at this
    | none =>
      have hr := look_right (e₂ := e₂) h1
      cases h2 : lookupDefine e₂ v.desc with
      | none =>
        refine ⟨.residual (.cmp op (.var v) (.string s)), .residual (.cmp op (.var v) (.string s)), fun d => ?_, fun d => ?_, fun d => ?_, fun c' h => ?_⟩
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, hr, h2]
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h2]
        · cases h; rfl
      | some val =>
        have := hk _ _ _ hl (hr.trans h2)
        cases val with
        | string t =>
          rcases hop with rfl | rfl
          · refine ⟨.residual (.cmp CmpOp.eq (.var v) (.string s)), .ofBool (t == s.desc), fun d => ?_, fun d => ?_, fun d => ?_,
              fun c' h => ?_⟩
            · simp [evalCondM, evalCmpLit, cmpString, h1]
            · simp [evalCondM, evalCmpLit, cmpString, hr, h2]
            · simp [evalCondM, evalCmpLit, cmpString, h2]
            · cases h; rfl
          · refine ⟨.residual (.cmp CmpOp.ne (.var v) (.string s)), .ofBool (t != s.desc), fun d => ?_, fun d => ?_, fun d => ?_,
              fun c' h => ?_⟩
            · simp [evalCondM, evalCmpLit, cmpString, h1]
            · simp [evalCondM, evalCmpLit, cmpString, hr, h2]
            · simp [evalCondM, evalCmpLit, cmpString, h2]
            · cases h; rfl
        | _ => simp [kindOf, hki] at this

  | @strR op v s i hop hl hki hs =>
    cases h1 : lookupDefine e₁ v.desc with
    | some val =>
      have hl' := look_left hdis h1
      have := hk _ _ _ hl hl'
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · refine ⟨.ofBool (t == s.desc), .ofBool (t == s.desc), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl,
            fun c' h => absurd h ofBool_ne_residual⟩
          · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1]
          · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, hl']
        · refine ⟨.ofBool (t != s.desc), .ofBool (t != s.desc), fun d => ?_, fun d => ?_, sec_ofBool.2 rfl,
            fun c' h => absurd h ofBool_ne_residual⟩
          · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1]
          · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, hl']
      | _ => simp [kindOf, hki] at this
    | none =>
      have hr := look_right (e₂ := e₂) h1
      cases h2 : lookupDefine e₂ v.desc with
      | none =>
        refine ⟨.residual (.cmp op (.string s) (.var v)), .residual (.cmp op (.string s) (.var v)), fun d => ?_, fun d => ?_, fun d => ?_, fun c' h => ?_⟩
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, hr, h2]
        · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h2]
        · cases h; rfl
      | some val =>
        have := hk _ _ _ hl (hr.trans h2)
        cases val with
        | string t =>
          rcases hop with rfl | rfl
          · refine ⟨.residual (.cmp CmpOp.eq (.string s) (.var v)), .ofBool (t == s.desc), fun d => ?_, fun d => ?_, fun d => ?_,
              fun c' h => ?_⟩
            · simp [evalCondM, evalCmpLit, cmpString, h1]
            · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, hr, h2]
            · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h2]
            · cases h; rfl
          · refine ⟨.residual (.cmp CmpOp.ne (.string s) (.var v)), .ofBool (t != s.desc), fun d => ?_, fun d => ?_, fun d => ?_,
              fun c' h => ?_⟩
            · simp [evalCondM, evalCmpLit, cmpString, h1]
            · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, hr, h2]
            · simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h2]
            · cases h; rfl
        | _ => simp [kindOf, hki] at this

  | not _ ih =>
    obtain ⟨r₁, r, h1, h2, hs, hn⟩ := ih
    refine ⟨r₁.neg, r.neg, not_run e₁ _ r₁ h1, not_run _ _ r h2, sec_neg hs, ?_⟩
    intro c' hc
    cases r₁ with
    | true_ => cases hc
    | false_ => cases hc
    | residual x => cases hc; rfl
  | @verVer op x1 y1 z1 x2 y2 z2 =>
    refine ⟨.ofBool (op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2))),
      .ofBool (op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2))), fun d => ?_, fun d => ?_,
      sec_ofBool.2 rfl, fun c' h => absurd h ofBool_ne_residual⟩ <;> simp [evalCondM, evalCmpLit]
  | @strStr op s1 s2 hop =>
    rcases hop with rfl | rfl
    · refine ⟨.ofBool (s1.desc == s2.desc), .ofBool (s1.desc == s2.desc), fun d => ?_, fun d => ?_,
        sec_ofBool.2 rfl, fun c' h => absurd h ofBool_ne_residual⟩ <;> simp [evalCondM, evalCmpLit]
    · refine ⟨.ofBool (s1.desc != s2.desc), .ofBool (s1.desc != s2.desc), fun d => ?_, fun d => ?_,
        sec_ofBool.2 rfl, fun c' h => absurd h ofBool_ne_residual⟩ <;> simp [evalCondM, evalCmpLit]
  | @bool op a b hop ha hb _ _ iha ihb =>
    obtain ⟨ra₁, ra, ha1, ha2, has, han⟩ := iha
    obtain ⟨rb₁, rb, hb1, hb2, hbs, hbn⟩ := ihb
    have hl : Cond.isLiteral a = false ∧ Cond.isLiteral b = false := by
      cases a <;> cases b <;> simp_all [isLiteral, Cond.isLiteral]
    have hop' : (op == .eq || op == .ne) = true := by rcases hop with rfl | rfl <;> rfl
    have run_cmp : ∀ (e : List (String × CondValue)) (x y : CondResult),
        (∀ d, (evalCondM e a).run d = pure (x, d)) → (∀ d, (evalCondM e b).run d = pure (y, d)) →
        ∀ d, (evalCondM e (.cmp op a b)).run d = pure (combineBool op x y, d) := by
      intro e x y hx hy d
      simp only [evalCondM, Complete.evalCmpLit_none e _ op ha hb, hop', hl.1, hl.2,
        Bool.not_false, Bool.and_self, ite_true, StateT.run_bind, hy d, hx d, pure_bind,
        StateT.run_pure]
    refine ⟨combineBool op ra₁ rb₁, combineBool op ra rb, run_cmp e₁ _ _ ha1 hb1,
      run_cmp _ _ _ ha2 hb2, ?_, ?_⟩
    · cases ra₁ with
      | true_ =>
        simp only [Sec] at has; subst has
        rcases hop with rfl | rfl
        · exact hbs
        · exact sec_neg hbs
      | false_ =>
        simp only [Sec] at has; subst has
        rcases hop with rfl | rfl
        · exact sec_neg hbs
        · exact hbs
      | residual ca =>
        cases rb₁ with
        | true_ =>
          simp only [Sec] at hbs; subst hbs
          rw [combine_true_right, combine_true_right]
          rcases hop with rfl | rfl
          · exact has
          · exact sec_neg has
        | false_ =>
          simp only [Sec] at hbs; subst hbs
          rw [combine_false_right, combine_false_right]
          rcases hop with rfl | rfl
          · exact sec_neg has
          · exact has
        | residual cb =>
          intro d
          have hca := han ca rfl
          have hcb := hbn cb rfl
          have hlc : Cond.isLiteral ca = false ∧ Cond.isLiteral cb = false := by
            cases ca <;> cases cb <;> simp_all [isLiteral, Cond.isLiteral]
          simp only [combineBool, evalCondM, Complete.evalCmpLit_none e₂ _ op hca hcb, hop', hlc.1,
            hlc.2, Bool.not_false, Bool.and_self, ite_true, StateT.run_bind, hbs d, has d, pure_bind,
            StateT.run_pure]
    · intro c' hc
      cases ra₁ with
      | true_ =>
        rcases hop with rfl | rfl
        · exact hbn c' hc
        · exact neg_nonLit hbn c' hc
      | false_ =>
        rcases hop with rfl | rfl
        · exact neg_nonLit hbn c' hc
        · exact hbn c' hc
      | residual ca =>
        cases rb₁ with
        | true_ =>
          rw [combine_true_right] at hc
          rcases hop with rfl | rfl
          · exact han c' hc
          · exact neg_nonLit han c' hc
        | false_ =>
          rw [combine_false_right] at hc
          rcases hop with rfl | rfl
          · exact neg_nonLit han c' hc
          · exact han c' hc
        | residual cb => cases hc; rfl

  | @and l _ ih =>
    let f₁ : Cond → CondResult := fun c => ((evalCondM e₁ c).run #[]).1
    let g : Cond → CondResult := fun c => ((evalCondM (e₁ ++ e₂) c).run #[]).1
    let f₂ : Cond → CondResult := fun c => ((evalCondM e₂ c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e₁ c).run d = pure (f₁ c, d)) ∧
        (∀ d, (evalCondM (e₁ ++ e₂) c).run d = pure (g c, d)) ∧ Sec e₂ (f₁ c) (g c) ∧
        ∀ c', f₁ c = .residual c' → isLiteral c' = false := by
      intro c hc
      obtain ⟨r₁, r, h1, h2, hs, hn⟩ := ih c hc
      have e1 : f₁ c = r₁ := by simp only [f₁, h1 #[]]; rfl
      have e2 : g c = r := by simp only [g, h2 #[]]; rfl
      rw [e1, e2]
      exact ⟨h1, h2, hs, hn⟩
    have hrun₁ := evalAnd_with e₁ f₁ l (fun c hc => (hQ c hc).1) [] 
    have hrun := evalAnd_with (e₁ ++ e₂) g l (fun c hc => (hQ c hc).2.1) []
    refine ⟨andWith f₁ [] l, andWith g [] l, fun d => ?_, fun d => ?_, ?_, ?_⟩
    · simp only [evalCondM]; exact hrun₁ d
    · simp only [evalCondM]; exact hrun d
    · by_cases hstop : ∃ c ∈ l, f₁ c = .false_
      · obtain ⟨c, hc, hf⟩ := hstop
        have hgc : g c = .false_ := by
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        rw [andWith_false f₁ l ⟨c, hc, hf⟩, andWith_false g l ⟨c, hc, hgc⟩]
        rfl
      · have hno : ∀ c ∈ l, f₁ c ≠ .false_ := fun c hc h => hstop ⟨c, hc, h⟩
        -- the second pass sees, for each residual, what the combined pass sees
        have hres : ∀ c ∈ l, ∀ c', f₁ c = .residual c' →
            (∀ d, (evalCondM e₂ c').run d = pure (g c, d)) := by
          intro c hc c' hf
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        have hf2 : ∀ c ∈ l, ∀ c', f₁ c = .residual c' → g c = f₂ c' := by
          intro c hc c' hf
          simp only [f₂, hres c hc c' hf #[]]; rfl
        have hT : ∀ c ∈ l, f₁ c = .true_ → g c = .true_ := by
          intro c hc hf
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        have htr := andWith_transfer f₁ g f₂ l hT hf2 hno []
        have hL : ∀ c' ∈ l.filterMap (resOf ∘ f₁), ∀ d, (evalCondM e₂ c').run d = pure (f₂ c', d) := by
          intro c' hc' d
          obtain ⟨c, hc, hf⟩ := List.mem_filterMap.mp hc'
          have hf' : f₁ c = .residual c' := by
            simp only [Function.comp_apply] at hf
            cases h : f₁ c <;> simp_all [resOf]
          rw [hres c hc c' hf' d, hf2 c hc c' hf']
        rw [andWith_noFalse f₁ l hno [], htr]
        simp only [List.reverse_nil, List.nil_append]
        generalize hLdef : l.filterMap (resOf ∘ f₁) = L at hL
        rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · rfl
        · intro d; rw [andWith_single]; exact hL x (by simp) d
        · intro d
          simp only [evalCondM]
          exact evalAnd_with e₂ f₂ _ hL [] d
    · intro c' hc
      by_cases hstop : ∃ c ∈ l, f₁ c = .false_
      · rw [andWith_false f₁ l hstop] at hc; cases hc
      · have hno : ∀ c ∈ l, f₁ c ≠ .false_ := fun c hc h => hstop ⟨c, hc, h⟩
        rw [andWith_noFalse f₁ l hno []] at hc
        simp only [List.reverse_nil, List.nil_append] at hc
        generalize hLdef : l.filterMap (resOf ∘ f₁) = L at hc
        rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · cases hc
        · simp only [foldAnd] at hc
          cases hc
          have hx : c' ∈ l.filterMap (resOf ∘ f₁) := by rw [hLdef]; simp
          obtain ⟨c, hcl, hf⟩ := List.mem_filterMap.mp hx
          have hf' : f₁ c = .residual c' := by
            simp only [Function.comp_apply] at hf
            cases h : f₁ c <;> simp_all [resOf]
          exact (hQ c hcl).2.2.2 c' hf'
        · simp only [foldAnd] at hc; cases hc; rfl

  | @or l _ ih =>
    let f₁ : Cond → CondResult := fun c => ((evalCondM e₁ c).run #[]).1
    let g : Cond → CondResult := fun c => ((evalCondM (e₁ ++ e₂) c).run #[]).1
    let f₂ : Cond → CondResult := fun c => ((evalCondM e₂ c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e₁ c).run d = pure (f₁ c, d)) ∧
        (∀ d, (evalCondM (e₁ ++ e₂) c).run d = pure (g c, d)) ∧ Sec e₂ (f₁ c) (g c) ∧
        ∀ c', f₁ c = .residual c' → isLiteral c' = false := by
      intro c hc
      obtain ⟨r₁, r, h1, h2, hs, hn⟩ := ih c hc
      have e1 : f₁ c = r₁ := by simp only [f₁, h1 #[]]; rfl
      have e2 : g c = r := by simp only [g, h2 #[]]; rfl
      rw [e1, e2]
      exact ⟨h1, h2, hs, hn⟩
    have hrun₁ := evalOr_with e₁ f₁ l (fun c hc => (hQ c hc).1) [] 
    have hrun := evalOr_with (e₁ ++ e₂) g l (fun c hc => (hQ c hc).2.1) []
    refine ⟨orWith f₁ [] l, orWith g [] l, fun d => ?_, fun d => ?_, ?_, ?_⟩
    · simp only [evalCondM]; exact hrun₁ d
    · simp only [evalCondM]; exact hrun d
    · by_cases hstop : ∃ c ∈ l, f₁ c = .true_
      · obtain ⟨c, hc, hf⟩ := hstop
        have hgc : g c = .true_ := by
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        rw [orWith_true f₁ l ⟨c, hc, hf⟩, orWith_true g l ⟨c, hc, hgc⟩]
        rfl
      · have hno : ∀ c ∈ l, f₁ c ≠ .true_ := fun c hc h => hstop ⟨c, hc, h⟩
        -- the second pass sees, for each residual, what the combined pass sees
        have hres : ∀ c ∈ l, ∀ c', f₁ c = .residual c' →
            (∀ d, (evalCondM e₂ c').run d = pure (g c, d)) := by
          intro c hc c' hf
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        have hf2 : ∀ c ∈ l, ∀ c', f₁ c = .residual c' → g c = f₂ c' := by
          intro c hc c' hf
          simp only [f₂, hres c hc c' hf #[]]; rfl
        have hT : ∀ c ∈ l, f₁ c = .false_ → g c = .false_ := by
          intro c hc hf
          have := (hQ c hc).2.2.1; rw [hf] at this; exact this
        have htr := orWith_transfer f₁ g f₂ l hT hf2 hno []
        have hL : ∀ c' ∈ l.filterMap (resOf ∘ f₁), ∀ d, (evalCondM e₂ c').run d = pure (f₂ c', d) := by
          intro c' hc' d
          obtain ⟨c, hc, hf⟩ := List.mem_filterMap.mp hc'
          have hf' : f₁ c = .residual c' := by
            simp only [Function.comp_apply] at hf
            cases h : f₁ c <;> simp_all [resOf]
          rw [hres c hc c' hf' d, hf2 c hc c' hf']
        rw [orWith_noTrue f₁ l hno [], htr]
        simp only [List.reverse_nil, List.nil_append]
        generalize hLdef : l.filterMap (resOf ∘ f₁) = L at hL
        rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · rfl
        · intro d; rw [orWith_single]; exact hL x (by simp) d
        · intro d
          simp only [evalCondM]
          exact evalOr_with e₂ f₂ _ hL [] d
    · intro c' hc
      by_cases hstop : ∃ c ∈ l, f₁ c = .true_
      · rw [orWith_true f₁ l hstop] at hc; cases hc
      · have hno : ∀ c ∈ l, f₁ c ≠ .true_ := fun c hc h => hstop ⟨c, hc, h⟩
        rw [orWith_noTrue f₁ l hno []] at hc
        simp only [List.reverse_nil, List.nil_append] at hc
        generalize hLdef : l.filterMap (resOf ∘ f₁) = L at hc
        rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · cases hc
        · simp only [foldOr] at hc
          cases hc
          have hx : c' ∈ l.filterMap (resOf ∘ f₁) := by rw [hLdef]; simp
          obtain ⟨c, hcl, hf⟩ := List.mem_filterMap.mp hx
          have hf' : f₁ c = .residual c' := by
            simp only [Function.comp_apply] at hf
            cases h : f₁ c <;> simp_all [resOf]
          exact (hQ c hcl).2.2.2 c' hf'
        · simp only [foldOr] at hc; cases hc; rfl

end

theorem evalCond_of_run' {e : List (String × CondValue)} {c : Cond} {r : CondResult}
    (h : ∀ d, (evalCondM e c).run d = pure (r, d)) : evalCond e c = .ok r := by
  simp only [evalCond]; rw [h #[]]; rfl

/-- Composition at the evaluator's public entry point. -/
theorem evalCond_compose {vs : Vars} {e₁ e₂ : List (String × CondValue)} (hdis : Disjoint e₁ e₂)
    (hk : Kinded vs (e₁ ++ e₂)) {c : Cond} (hc : WellFormed vs c) :
    ∃ r₁, evalCond e₁ c = .ok r₁ ∧
      evalCond (e₁ ++ e₂) c = (match r₁ with | .residual c' => evalCond e₂ c' | r => .ok r) := by
  obtain ⟨r₁, r, h1, h2, hs, _⟩ := compose hdis hk hc
  refine ⟨r₁, evalCond_of_run' h1, ?_⟩
  rw [evalCond_of_run' h2]
  cases r₁ with
  | true_ => simp only [Sec] at hs; rw [hs]
  | false_ => simp only [Sec] at hs; rw [hs]
  | residual c' => exact (evalCond_of_run' hs).symm

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Compose
