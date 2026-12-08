module

public import Silmaril.Formats.JsonSchema.Annotation.Defs
public import Silmaril.Proofs.Formats.JsonSchema.Eval

/-! `evalA` extends `eval`, and is monotone in fuel. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema.Annotation

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Annotation
open Silmaril.Proofs.Formats.JsonSchema

variable {L : Type}

/-! ## Extension of `eval` -/

theorem keywordA_fst_eq [DecidableEq L] (D : Dialect L) (doc : Document)
    (ans : Schema → Inst L → Answer) (ks : List Keyword) (k : Keyword) (v : Inst L)
    (hk : ∀ s, k = .ifSchema s →
      ((siblingThen ks).isNone && (siblingElse ks).isNone) = false) :
    (keywordA D doc ans ks k v).1 =
      (plan D doc.defs ks k v).bind (Plan.runWith Verdict.early fun s v => (ans s v).1) := by
  cases k
  case ifSchema s =>
    have := hk s rfl
    unfold keywordA planA
    simp only [this, Bool.false_eq_true, ite_false]
    cases plan D doc.defs ks (.ifSchema s) v <;> simp [Plan.runWith, Function.comp_def]
  all_goals
    unfold keywordA planA
    dsimp only
    split <;> rename_i h <;> simp only [Option.map_eq_none_iff, Option.map_eq_some_iff] at h
    · simp [h]
    · obtain ⟨p, hp, hpr⟩ := h
      cases hpr
      simp [hp, Plan.runWith, Function.comp_def]

theorem early_count_zero (xs : List (Option Bool)) :
    Verdict.early (.count 0 none) xs = some true := by
  simp [Verdict.early, Verdict.countEarly]

theorem step_le_stepA [DecidableEq L] (D : Dialect L) (doc : Document)
    {r : Schema → Inst L → Option Bool} {ans : Schema → Inst L → Answer}
    (h : Approx r fun s v => (ans s v).1) :
    Approx (stepWith Verdict.early D doc r) fun s v => (stepA D doc ans s v).1 := by
  intro s v
  cases s with
  | bool b => exact OLe.refl _
  | obj ks =>
    simp only [stepWith, stepA, List.map_map]
    refine early_mono _ _ _ (forall₂_map (fun k => ?_) ks)
    simp only [Function.comp_def]
    by_cases hu : isUnevaluated k = true
    · simp only [hu, ite_true]
      cases k <;> simp [isUnevaluated] at hu
      all_goals cases v
      all_goals
        intro b hb
        simp [plan, Plan.runWith, Plan.const, early_count_zero] at hb
        try (subst hb; simp [unevaluatedA])
    · simp only [hu, Bool.false_eq_true, ite_false]
      by_cases hif : ∃ s, k = .ifSchema s ∧
          ((siblingThen ks).isNone && (siblingElse ks).isNone) = true
      · obtain ⟨s, rfl, hs⟩ := hif
        have h1 : (keywordA D doc ans ks (.ifSchema s) v).1 = some true := by
          unfold keywordA planA
          simp only [hs, ite_true]
          exact early_count_zero _
        rw [h1]
        intro b hb
        simp only [plan, hs, ite_true, Option.bind_some, Plan.runWith, Plan.const] at hb
        simpa [early_count_zero] using hb.symm
      · have hk : ∀ s, k = .ifSchema s →
            ((siblingThen ks).isNone && (siblingElse ks).isNone) = false := by
          intro s hs
          cases hb : ((siblingThen ks).isNone && (siblingElse ks).isNone)
          · rfl
          · exact absurd ⟨s, hs, hb⟩ hif
        rw [keywordA_fst_eq D doc ans ks k v hk]
        exact bind_approx _ (run_approx early_mono h)

theorem eval_le_evalA [DecidableEq L] (D : Dialect L) (doc : Document) :
    ∀ n, Approx (eval D doc n) fun s v => (evalA D doc n s v).1
  | 0 => fun _ _ => OLe.none _
  | n + 1 => step_le_stepA D doc (eval_le_evalA D doc n)


/-! ## Monotonicity in fuel -/

def AOLe (a b : Answer) : Prop := OLe a.1 b.1 ∧ OLe a.2 b.2

def ApproxA (r₁ r₂ : Schema → Inst L → Answer) : Prop := ∀ s v, AOLe (r₁ s v) (r₂ s v)

inductive LE2 {β : Type} (R : β → β → Prop) : List β → List β → Prop
  | nil : LE2 R [] []
  | cons {x y xs ys} : R x y → LE2 R xs ys → LE2 R (x :: xs) (y :: ys)

theorem le2_map {α β : Type} {R : β → β → Prop} {f g : α → β} (h : ∀ a, R (f a) (g a)) :
    ∀ xs : List α, LE2 R (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (le2_map h xs)

theorem le2_map' {β γ : Type} {R : β → β → Prop} {S : γ → γ → Prop} {f : β → γ}
    (h : ∀ a b, R a b → S (f a) (f b)) : ∀ {xs ys : List β}, LE2 R xs ys →
      LE2 S (xs.map f) (ys.map f)
  | _, _, .nil => .nil
  | _, _, .cons hxy hs => .cons (h _ _ hxy) (le2_map' h hs)

theorem pw_of_le2 : ∀ {xs ys : List (Option Bool)}, LE2 OLe xs ys → PW xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (pw_of_le2 hs)

theorem mapM_le2 {β : Type} : ∀ {xs ys : List (Option β)}, LE2 OLe xs ys →
    OLe (xs.mapM id) (ys.mapM id)
  | _, _, .nil => OLe.refl _
  | x :: xs, y :: ys, .cons hxy hs => by
    intro r hr
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, id] at hr ⊢
    cases hx : x with
    | none => simp [hx] at hr
    | some a =>
      cases hxs : xs.mapM id with
      | none => simp [hx, hxs] at hr
      | some as =>
        simp [hx, hxs] at hr
        simp [hxy a hx, mapM_le2 hs as hxs, hr]

theorem unionAll_mono {xs ys : List (Option Ann)} (h : LE2 OLe xs ys) :
    OLe (unionAll xs) (unionAll ys) := by
  intro r hr
  unfold unionAll at hr ⊢
  cases hx : xs.mapM id with
  | none => simp [hx] at hr
  | some as => simp [mapM_le2 h as hx]; simpa [hx] using hr

theorem onSuccess_mono {a b : Answer} (h : AOLe a b) : OLe (onSuccess a) (onSuccess b) := by
  intro r hr
  rcases a with ⟨av, aa⟩
  rcases b with ⟨bv, ba⟩
  obtain ⟨h1, h2⟩ := h
  cases av with
  | none => simp [onSuccess] at hr
  | some c =>
    have := h1 c rfl
    simp only at this
    subst this
    cases c <;> simp [onSuccess] at hr ⊢
    · exact hr
    · exact h2 r hr

theorem apply_mono (r : AnnRule) : ∀ {as bs : List Answer}, LE2 AOLe as bs →
    OLe (r.apply as) (r.apply bs) := by
  intro as bs h
  cases r with
  | const a => exact OLe.refl _
  | union => exact unionAll_mono (le2_map' (R := AOLe) (f := onSuccess) (fun _ _ h => onSuccess_mono h) h)
  | cond =>
    match as, bs, h with
    | [(c, ca), (t, ta), (e, ea)], [(c', ca'), (t', ta'), (e', ea')],
        .cons hc (.cons ht (.cons he .nil)) =>
      simp only [AnnRule.apply]
      cases c with
      | none => exact OLe.none _
      | some c =>
        have hc' := hc.1 c rfl
        simp only at hc'
        rw [hc']
        cases c
        · exact he.2
        · exact unionAll_mono (.cons hc.2 (.cons ht.2 .nil))
    | [], [], .nil => exact OLe.refl _
    | [_], [_], .cons _ .nil => exact OLe.refl _
    | [_, _], [_, _], .cons _ (.cons _ .nil) => exact OLe.refl _
    | _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _, .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      exact OLe.refl _
  | ifOnly =>
    match as, bs, h with
    | [a], [b], .cons hab .nil => exact onSuccess_mono hab
    | [], [], .nil => exact OLe.refl _
    | _ :: _ :: _, _ :: _ :: _, .cons _ (.cons _ _) => exact OLe.refl _
  | indices idx =>
    simp only [AnnRule.apply]
    apply unionAll_mono
    induction idx generalizing as bs with
    | nil => cases h <;> exact .nil
    | cons i idx ih =>
      cases h with
      | nil => exact .nil
      | @cons a b as' bs' hab hs =>
        simp only [List.zip_cons_cons, List.map_cons]
        refine .cons ?_ (ih hs)
        intro r hr
        cases ha : a.1 with
        | none => simp [ha] at hr
        | some c =>
          have hb : b.1 = some c := hab.1 c ha
          simp only [ha] at hr
          simp only [hb]
          exact hr

theorem keywordA_mono [DecidableEq L] (D : Dialect L) (doc : Document)
    {r₁ r₂ : Schema → Inst L → Answer} (h : ApproxA r₁ r₂) (ks : List Keyword) (k : Keyword)
    (v : Inst L) : AOLe (keywordA D doc r₁ ks k v) (keywordA D doc r₂ ks k v) := by
  unfold keywordA
  split
  · exact ⟨OLe.refl _, OLe.refl _⟩
  · rename_i p r _
    have hl : LE2 AOLe (p.queries.map fun q => r₁ q.1 q.2) (p.queries.map fun q => r₂ q.1 q.2) :=
      le2_map (fun (q : Schema × Inst L) => h q.1 q.2) _
    exact ⟨early_mono _ _ _ (pw_of_le2 (le2_map' (fun _ _ hab => hab.1) hl)), apply_mono r hl⟩

theorem early_map_mono {α : Type} (vd : Verdict) (f g : α → Answer)
    (hfg : ∀ a, AOLe (f a) (g a)) (xs : List α) :
    OLe (vd.early (xs.map fun a => (f a).1)) (vd.early (xs.map fun a => (g a).1)) :=
  early_mono _ _ _ (pw_of_le2 (le2_map (fun a => (hfg a).1) xs))

theorem unevaluatedA_mono [DecidableEq L] {r₁ r₂ : Schema → Inst L → Answer} (h : ApproxA r₁ r₂)
    {e₁ e₂ : Option Ann} (he : OLe e₁ e₂) (k : Keyword) (v : Inst L) :
    AOLe (unevaluatedA r₁ e₁ k v) (unevaluatedA r₂ e₂ k v) := by
  cases e₁ with
  | none =>
    cases k <;> cases v <;> simp only [unevaluatedA] <;>
      first | exact ⟨OLe.none _, OLe.none _⟩ | exact ⟨OLe.refl _, OLe.refl _⟩
  | some x =>
    rw [he x rfl]
    cases k <;> cases v <;> simp only [unevaluatedA] <;> dsimp only [AOLe] <;>
      first
      | exact ⟨OLe.refl _, OLe.refl _⟩
      | exact ⟨early_map_mono _ _ _ (fun _ => h _ _) _, OLe.refl _⟩

theorem stepA_mono [DecidableEq L] (D : Dialect L) (doc : Document)
    {r₁ r₂ : Schema → Inst L → Answer} (h : ApproxA r₁ r₂) :
    ApproxA (stepA D doc r₁) (stepA D doc r₂) := by
  intro s v
  cases s with
  | bool b => exact ⟨OLe.refl _, OLe.refl _⟩
  | obj ks =>
    have he : OLe (unionAll ((ks.filter fun k => !isUnevaluated k).map fun k =>
        (keywordA D doc r₁ ks k v).2)) (unionAll ((ks.filter fun k => !isUnevaluated k).map
        fun k => (keywordA D doc r₂ ks k v).2)) :=
      unionAll_mono (le2_map (fun k => (keywordA_mono D doc h ks k v).2) _)
    have hres := le2_map (R := AOLe) (fun k => show AOLe
      (if isUnevaluated k then unevaluatedA r₁ _ k v else keywordA D doc r₁ ks k v)
      (if isUnevaluated k then unevaluatedA r₂ _ k v else keywordA D doc r₂ ks k v) by
        split
        · exact unevaluatedA_mono h he k v
        · exact keywordA_mono D doc h ks k v) ks
    have hv := early_mono .all _ _ (pw_of_le2 (le2_map' (fun _ _ hab => hab.1) hres))
    have ha := unionAll_mono (le2_map' (fun _ _ hab => hab.2) hres)
    simp only [stepA]
    refine ⟨hv, ?_⟩
    revert hv
    generalize Verdict.early .all _ = x₁
    generalize Verdict.early .all _ = x₂
    intro hv
    cases x₁ with
    | none => exact OLe.none _
    | some b =>
      rw [hv b rfl]
      cases b
      · exact OLe.refl _
      · exact ha

theorem evalA_succ_approx [DecidableEq L] (D : Dialect L) (doc : Document) :
    ∀ n, ApproxA (evalA D doc n) (evalA D doc (n + 1))
  | 0 => fun _ _ => ⟨OLe.none _, OLe.none _⟩
  | n + 1 => stepA_mono D doc (evalA_succ_approx D doc n)

theorem evalA_mono [DecidableEq L] (D : Dialect L) (doc : Document) {n m : Nat} (hnm : n ≤ m)
    {s : Schema} {v : Inst L} {b : Bool} (h : (evalA D doc n s v).1 = some b) :
    (evalA D doc m s v).1 = some b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (evalA_succ_approx D doc _ s v).1 b ih

theorem decidesA_unique [DecidableEq L] (D : Dialect L) (doc : Document) {s : Schema}
    {v : Inst L} {b c : Bool} (hb : DecidesA D doc s v b) (hc : DecidesA D doc s v c) : b = c := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨m, hm⟩ := hc
  have h₁ := evalA_mono D doc (Nat.le_max_left n m) hn
  have h₂ := evalA_mono D doc (Nat.le_max_right n m) hm
  rw [h₁] at h₂
  exact Option.some.inj h₂

end Silmaril.Proofs.Formats.JsonSchema.Annotation
