module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Compose
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeAttrs

@[expose] public section

/-! # Proofs: specialization under the same bindings is idempotent

Proofs of the idempotence theorems of `Silmaril.Wasm.Wax.Full.Conditions.Thms`. `fixed`,
by induction on `WellFormed`: under bindings `e` whose present bindings agree with the
scanned kinds, the evaluator answers without diagnostic, and a residual answer
`.residual c'` is answered again by `.residual c'` when `c'` is evaluated under `e` (an atom stays
residual because its variable is unbound; `not` and `=`/`!=` rebuild the same residual;
`all`/`any` re-evaluate a residual list whose elements are each fixed, by
`Compose.andWith_noFalse`). `fields_idem` lifts this through `specFields`: a decided guard
leaves branches already specialized, and a residual guard is re-evaluated to itself. This
is not derived from the composition law, whose bindings must be disjoint. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Idem

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Compose (andWith orWith resOf foldAnd foldOr evalAnd_with evalOr_with andWith_false orWith_true
  andWith_noFalse orWith_noTrue andWith_single orWith_single not_run combine_true_right
  combine_false_right neg_nonLit ofBool_ne_residual)

/-- The fixed-point property of one condition under bindings `e`: the evaluator returns a
result without diagnostic, and for a residual result `.residual c'`, `c'` is non-literal and
evaluating it under `e` answers `.residual c'`. -/
def FP (e : List (String × CondValue)) (c : Cond) : Prop :=
  ∃ r, (∀ d, (evalCondM e c).run d = pure (r, d)) ∧
    ∀ c', r = .residual c' → (∀ d, (evalCondM e c').run d = pure (.residual c', d)) ∧
      isLiteral c' = false

theorem fp_of_ofBool {e : List (String × CondValue)} {c : Cond} {b : Bool}
    (h : ∀ d, (evalCondM e c).run d = pure (.ofBool b, d)) : FP e c :=
  ⟨_, h, fun _ hc => absurd hc ofBool_ne_residual⟩

/-- The residual part of `FP`. -/
def Fix (e : List (String × CondValue)) (r : CondResult) : Prop :=
  ∀ c', r = .residual c' → (∀ d, (evalCondM e c').run d = pure (.residual c', d)) ∧
    isLiteral c' = false

theorem fix_neg {e : List (String × CondValue)} {r : CondResult} (h : Fix e r) : Fix e r.neg := by
  intro c' hc
  cases r with
  | true_ => cases hc
  | false_ => cases hc
  | residual x =>
    cases hc
    exact ⟨not_run e x (.residual x) (h x rfl).1, rfl⟩

theorem andWith_self (f : Cond → CondResult) (L : List Cond) (h : ∀ x ∈ L, f x = .residual x) :
    andWith f [] L = foldAnd L := by
  rw [andWith_noFalse f L (fun x hx => by rw [h x hx]; simp)]
  simp only [List.reverse_nil, List.nil_append]
  congr 1
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.filterMap_cons, Function.comp_apply, h x (by simp), resOf]
    rw [ih (fun y hy => h y (by simp [hy]))]

theorem orWith_self (f : Cond → CondResult) (L : List Cond) (h : ∀ x ∈ L, f x = .residual x) :
    orWith f [] L = foldOr L := by
  rw [orWith_noTrue f L (fun x hx => by rw [h x hx]; simp)]
  simp only [List.reverse_nil, List.nil_append]
  congr 1
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.filterMap_cons, Function.comp_apply, h x (by simp), resOf]
    rw [ih (fun y hy => h y (by simp [hy]))]

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

theorem fixed (c : Cond) (hc : WellFormed vs c) : FP e c := by
  induction hc with
  | @var v i hl hki =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | bool b => exact fp_of_ofBool (b := b) (fun d => by simp [evalCondM, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨.residual (.var v), fun d => by simp [evalCondM, h1], fun c' h => ?_⟩
      cases h; exact ⟨fun d => by simp [evalCondM, h1], rfl⟩

  | @verL op v x y z i hl hki hx =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | version a b c =>
        exact fp_of_ofBool (b := op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z)))
          (fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨.residual (.cmp op (.var v) (.version x y z)),
        fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1], fun c' h => ?_⟩
      cases h; exact ⟨fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1], rfl⟩

  | @verR op v x y z i hl hki hx =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | version a b c =>
        exact fp_of_ofBool (b := op.swap.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z)))
          (fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨.residual (.cmp op (.version x y z) (.var v)),
        fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1], fun c' h => ?_⟩
      cases h; exact ⟨fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1], rfl⟩

  | @strL op v s i hop hl hki hs =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · exact fp_of_ofBool (b := t == s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, h1])
        · exact fp_of_ofBool (b := t != s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨.residual (.cmp op (.var v) (.string s)), fun d => ?_, fun c' h => ?_⟩
      · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
      · cases h
        refine ⟨fun d => ?_, rfl⟩
        rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]

  | @strR op v s i hop hl hki hs =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · exact fp_of_ofBool (b := t == s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1])
        · exact fp_of_ofBool (b := t != s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨.residual (.cmp op (.string s) (.var v)), fun d => ?_, fun c' h => ?_⟩
      · rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
      · cases h
        refine ⟨fun d => ?_, rfl⟩
        rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]

  | @verVer op x1 y1 z1 x2 y2 z2 =>
    exact fp_of_ofBool (b := op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2)))
      (fun d => by simp [evalCondM, evalCmpLit])
  | @strStr op s1 s2 hop =>
    rcases hop with rfl | rfl
    · exact fp_of_ofBool (b := s1.desc == s2.desc) (fun d => by simp [evalCondM, evalCmpLit])
    · exact fp_of_ofBool (b := s1.desc != s2.desc) (fun d => by simp [evalCondM, evalCmpLit])
  | not _ ih =>
    obtain ⟨r, h, hf⟩ := ih
    exact ⟨r.neg, not_run e _ r h, fix_neg hf⟩
  | @bool op a b hop ha hb _ _ iha ihb =>
    obtain ⟨ra, ha1, haf⟩ := iha
    obtain ⟨rb, hb1, hbf⟩ := ihb
    have hop' : (op == .eq || op == .ne) = true := by rcases hop with rfl | rfl <;> rfl
    have run_cmp : ∀ (a b : Cond), isLiteral a = false → isLiteral b = false → ∀ (x y : CondResult),
        (∀ d, (evalCondM e a).run d = pure (x, d)) → (∀ d, (evalCondM e b).run d = pure (y, d)) →
        ∀ d, (evalCondM e (.cmp op a b)).run d = pure (combineBool op x y, d) := by
      intro a b ha hb x y hx hy d
      have hl : Cond.isLiteral a = false ∧ Cond.isLiteral b = false := by
        cases a <;> cases b <;> simp_all [isLiteral, Cond.isLiteral]
      simp only [evalCondM, Complete.evalCmpLit_none e _ op ha hb, hop', hl.1, hl.2,
        Bool.not_false, Bool.and_self, ite_true, StateT.run_bind, hy d, hx d, pure_bind,
        StateT.run_pure]
    refine ⟨combineBool op ra rb, run_cmp a b ha hb ra rb ha1 hb1, ?_⟩
    cases ra with
    | true_ => rcases hop with rfl | rfl
               · exact hbf
               · exact fix_neg hbf
    | false_ => rcases hop with rfl | rfl
                · exact fix_neg hbf
                · exact hbf
    | residual ca =>
      cases rb with
      | true_ =>
        rw [combine_true_right]
        rcases hop with rfl | rfl
        · exact haf
        · exact fix_neg haf
      | false_ =>
        rw [combine_false_right]
        rcases hop with rfl | rfl
        · exact fix_neg haf
        · exact haf
      | residual cb =>
        intro c' hc
        cases hc
        obtain ⟨hca, hcan⟩ := haf ca rfl
        obtain ⟨hcb, hcbn⟩ := hbf cb rfl
        exact ⟨run_cmp ca cb hcan hcbn _ _ hca hcb, rfl⟩

  | @and l _ ih =>
    let f : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e c).run d = pure (f c, d)) ∧ Fix e (f c) := by
      intro c hc
      obtain ⟨r, h, hf⟩ := ih c hc
      have e1 : f c = r := by simp only [f, h #[]]; rfl
      rw [e1]; exact ⟨h, hf⟩
    refine ⟨andWith f [] l, fun d => by simp only [evalCondM]; exact evalAnd_with e f l (fun c hc => (hQ c hc).1) [] d, ?_⟩
    intro c' hc
    by_cases hstop : ∃ c ∈ l, f c = .false_
    · rw [andWith_false f l hstop] at hc; cases hc
    · have hno : ∀ c ∈ l, f c ≠ .false_ := fun c hc h => hstop ⟨c, hc, h⟩
      rw [andWith_noFalse f l hno []] at hc
      simp only [List.reverse_nil, List.nil_append] at hc
      -- every element of the residual list is fixed
      have hL : ∀ x ∈ l.filterMap (resOf ∘ f), (∀ d, (evalCondM e x).run d = pure (.residual x, d)) ∧
          isLiteral x = false := by
        intro x hx
        obtain ⟨c, hcl, hfx⟩ := List.mem_filterMap.mp hx
        have hf' : f c = .residual x := by
          simp only [Function.comp_apply] at hfx
          cases h : f c <;> simp_all [resOf]
        exact (hQ c hcl).2 x hf'
      generalize hLdef : l.filterMap (resOf ∘ f) = L at hc hL
      rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · cases hc
      · simp only [foldAnd] at hc; cases hc; exact hL c' (by simp)
      · simp only [foldAnd] at hc
        cases hc
        refine ⟨fun d => ?_, rfl⟩
        let f₂ : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
        have hf₂ : ∀ z ∈ x :: y :: ys, f₂ z = .residual z := by
          intro z hz; simp only [f₂, (hL z hz).1 #[]]; rfl
        simp only [evalCondM]
        rw [evalAnd_with e f₂ _ (fun z hz => by rw [hf₂ z hz]; exact (hL z hz).1) [] d, andWith_self f₂ _ hf₂]
        rfl

  | @or l _ ih =>
    let f : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e c).run d = pure (f c, d)) ∧ Fix e (f c) := by
      intro c hc
      obtain ⟨r, h, hf⟩ := ih c hc
      have e1 : f c = r := by simp only [f, h #[]]; rfl
      rw [e1]; exact ⟨h, hf⟩
    refine ⟨orWith f [] l, fun d => by simp only [evalCondM]; exact evalOr_with e f l (fun c hc => (hQ c hc).1) [] d, ?_⟩
    intro c' hc
    by_cases hstop : ∃ c ∈ l, f c = .true_
    · rw [orWith_true f l hstop] at hc; cases hc
    · have hno : ∀ c ∈ l, f c ≠ .true_ := fun c hc h => hstop ⟨c, hc, h⟩
      rw [orWith_noTrue f l hno []] at hc
      simp only [List.reverse_nil, List.nil_append] at hc
      -- every element of the residual list is fixed
      have hL : ∀ x ∈ l.filterMap (resOf ∘ f), (∀ d, (evalCondM e x).run d = pure (.residual x, d)) ∧
          isLiteral x = false := by
        intro x hx
        obtain ⟨c, hcl, hfx⟩ := List.mem_filterMap.mp hx
        have hf' : f c = .residual x := by
          simp only [Function.comp_apply] at hfx
          cases h : f c <;> simp_all [resOf]
        exact (hQ c hcl).2 x hf'
      generalize hLdef : l.filterMap (resOf ∘ f) = L at hc hL
      rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · cases hc
      · simp only [foldOr] at hc; cases hc; exact hL c' (by simp)
      · simp only [foldOr] at hc
        cases hc
        refine ⟨fun d => ?_, rfl⟩
        let f₂ : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
        have hf₂ : ∀ z ∈ x :: y :: ys, f₂ z = .residual z := by
          intro z hz; simp only [f₂, (hL z hz).1 #[]]; rfl
        simp only [evalCondM]
        rw [evalOr_with e f₂ _ (fun z hz => by rw [hf₂ z hz]; exact (hL z hz).1) [] d, orWith_self f₂ _ hf₂]
        rfl

end


/-! ## Fields -/

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

theorem fields_idem {fs : List (Located (ModuleField Loc))} (h : FieldGuards vs fs) :
    ∃ fs₁, specFields e fs = pure fs₁ ∧ specFields e fs₁ = pure fs₁ := by
  induction h with
  | nil => exact ⟨[], by simp [specFields], by simp [specFields]⟩
  | @plain f loc rest hnc h0 hu _ ih =>
    obtain ⟨r₁, h1, h2⟩ := ih
    exact ⟨⟨f, loc⟩ :: r₁, by simp [specFields, ComposeFields.spec_id_field e f hnc h0 hu loc, h1],
      by simp [specFields, ComposeFields.spec_id_field e f hnc h0 hu loc, h2]⟩
  | @cond c th el loc rest hc _ _ _ iht ihe ihr =>
    obtain ⟨t₁, ht1, ht2⟩ := iht
    obtain ⟨tl, tloc⟩ := th
    simp only at ht1
    obtain ⟨r₁, hr1, hr2⟩ := ihr
    obtain ⟨q, hq, hqf⟩ := fixed hk c hc
    have hs := ComposeFields.specEval_pure hq
    have hel : ∃ b₁ el₁,
        (match el with | some b => specFieldsBody e b | none => pure []) = pure b₁ ∧
        specFields e b₁ = pure b₁ ∧ specFieldsOpt e el = pure el₁ ∧ specFieldsOpt e el₁ = pure el₁ := by
      cases el with
      | none => exact ⟨[], none, rfl, by simp [specFields], by simp [specFieldsOpt], by simp [specFieldsOpt]⟩
      | some b =>
        obtain ⟨b₁, hb1, hb2⟩ := ihe b rfl
        obtain ⟨bl, bloc⟩ := b
        simp only at hb1
        exact ⟨b₁, some ⟨b₁, bloc⟩, by simp [specFieldsBody, hb1], hb2,
          by simp [specFieldsOpt, specFieldsLocated, hb1], by simp [specFieldsOpt, specFieldsLocated, hb2]⟩
    obtain ⟨b₁, el₁, hb1, hb2, ho1, ho2⟩ := hel
    cases q with
    | true_ =>
      refine ⟨t₁ ++ r₁, ?_, ?_⟩
      · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ hs, specFieldsBody, ht1, hr1]
      · rw [ComposeFields.specFields_append]; simp [ht2, hr2]
    | false_ =>
      refine ⟨b₁ ++ r₁, ?_, ?_⟩
      · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ hs]
        cases el <;> simp_all [ComposeStmts.spec_pure_eq_iff]
      · rw [ComposeFields.specFields_append]; simp [hb2, hr2]
    | residual c' =>
      have hs' := ComposeFields.specEval_pure (hqf c' rfl).1
      refine ⟨⟨.conditional c' ⟨t₁, tloc⟩ el₁, loc⟩ :: r₁, ?_, ?_⟩
      · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ hs, specFieldsLocated, ht1, ho1, hr1]
      · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ hs', specFieldsLocated, ht2, ho2, hr2]

/-- **Idempotence** on field-level guards: `specialize e` succeeds, and specializing its
result again under the same `e` gives it back, at exact `Module Loc` equality. -/
theorem specialize_idem_fields {m : Module Loc} (h : FieldGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ := by
  by_cases he : e = []
  · subst he; exact ⟨m, rfl, rfl⟩
  obtain ⟨fs₁, h1, h2⟩ := fields_idem hk h
  exact ⟨fs₁, ComposeFields.specialize_of_pure he h1, ComposeFields.specialize_of_pure he h2⟩

end


theorem evalCond_of_run {e : List (String × CondValue)} {c : Cond} {r : CondResult}
    (h : ∀ d, (evalCondM e c).run d = pure (r, d)) : evalCond e c = .ok r :=
  Compose.evalCond_of_run' h

/-- Idempotence at the evaluator's public entry point. -/
theorem evalCond_idem {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
    {c : Cond} (hc : WellFormed vs c) :
    ∃ r, evalCond e c = .ok r ∧ ∀ c', r = .residual c' → evalCond e c' = .ok (.residual c') := by
  obtain ⟨r, h, hf⟩ := fixed hk c hc
  exact ⟨r, evalCond_of_run h, fun c' hc' => evalCond_of_run (hf c' hc').1⟩


/-! ## Statement-level guards, through the shared traversal -/

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

/-- The fixed point as an instance of the traversal's guard hypothesis. -/
theorem qgen_idem : ∀ c, WellFormed vs c → ComposeStmts.QGen e e e c := by
  intro c hc
  obtain ⟨r, h, hf⟩ := fixed hk c hc
  refine ⟨r, r, h, h, ?_, fun c' hc' => (hf c' hc').2⟩
  cases r with
  | true_ => rfl
  | false_ => rfl
  | residual c' => exact (hf c' rfl).1

theorem fields_idem_stmt {fs : List (Located (ModuleField Loc))} (h : StmtGuards vs fs) :
    ∃ fs₁, specFields e fs = pure fs₁ ∧ specFields e fs₁ = pure fs₁ := by
  obtain ⟨fs₁, fs', h1, h2, h3⟩ := ComposeStmts.fields_compose_stmt_gen (qgen_idem hk) h
  have : fs₁ = fs' := ComposeStmts.spec_pure_inj (h1.symm.trans h3)
  subst this
  exact ⟨fs₁, h1, h2⟩

/-- **Idempotence** of `specialize e` with statement-level guards: it succeeds, and
specializing its result again under the same `e` gives it back. -/
theorem specialize_idem_stmts {m : Module Loc} (h : StmtGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ := by
  by_cases he : e = []
  · subst he; exact ⟨m, rfl, rfl⟩
  obtain ⟨fs₁, h1, h2⟩ := fields_idem_stmt hk h
  exact ⟨fs₁, ComposeFields.specialize_of_pure he h1, ComposeFields.specialize_of_pure he h2⟩

end


/-! ## Guarded attributes, through the shared traversal -/

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

theorem fields_idem_attrs {fs : List (Located (ModuleField Loc))} (h : AttrGuards vs fs) :
    ∃ fs₁, specFields e fs = pure fs₁ ∧ specFields e fs₁ = pure fs₁ := by
  obtain ⟨fs₁, fs', h1, h2, h3⟩ := ComposeAttrs.fields_compose_attrs_gen (qgen_idem hk) h
  have : fs₁ = fs' := ComposeStmts.spec_pure_inj (h1.symm.trans h3)
  subst this
  exact ⟨fs₁, h1, h2⟩

/-- **Idempotence** of `specialize e` with guarded attributes: it succeeds, and
specializing its result again under the same `e` gives it back. -/
theorem specialize_idem_attrs {m : Module Loc} (h : AttrGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ specialize e m₁ = .ok m₁ := by
  by_cases he : e = []
  · subst he; exact ⟨m, rfl, rfl⟩
  obtain ⟨fs₁, h1, h2⟩ := fields_idem_attrs hk h
  exact ⟨fs₁, ComposeFields.specialize_of_pure he h1, ComposeFields.specialize_of_pure he h2⟩

end

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Idem
