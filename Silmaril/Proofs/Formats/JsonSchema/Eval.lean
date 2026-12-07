module

public import Silmaril.Formats.JsonSchema.Defs

/-! Fuel monotonicity of `evalWith` for monotone verdict readings, monotonicity and totality of
`Verdict.early` and `Verdict.strict`, and the extension `evalStrict ⊑ eval`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema

open Silmaril.Formats.JsonSchema

variable {L : Type}

/-- Information order on partial answers. -/
def OLe {β : Type} (a b : Option β) : Prop := ∀ x, a = some x → b = some x

theorem OLe.refl {β : Type} (a : Option β) : OLe a a := fun _ h => h

theorem OLe.none {β : Type} (b : Option β) : OLe none b := fun _ h => nomatch h

/-- `r₁` approximates `r₂`: every decided answer of `r₁` is an answer of `r₂`. -/
def Approx (r₁ r₂ : Schema → Inst L → Option Bool) : Prop := ∀ s v, OLe (r₁ s v) (r₂ s v)

/-- Pointwise information order on answer lists. -/
inductive PW : List (Option Bool) → List (Option Bool) → Prop
  | nil : PW [] []
  | cons {x y xs ys} : OLe x y → PW xs ys → PW (x :: xs) (y :: ys)

/-- A reading is monotone if more information never retracts a verdict. -/
def Mono (c : Combine) : Prop :=
  ∀ v xs ys, PW xs ys → OLe (c v xs) (c v ys)

theorem mapM_approx {α β : Type} {f g : α → Option β} :
    ∀ (xs : List α) {ys : List β}, (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) →
      xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => by simpa using h
  | x :: xs, ys, hfg, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h ⊢
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        have hgx := hfg x (by simp) y hx
        have hgs := mapM_approx xs (fun x' hx' => hfg x' (by simp [hx'])) hxs
        simp [hgx, hgs, h]

theorem mapM_id_forall₂ {xs ys : List (Option Bool)} (h : PW xs ys)
    {bs : List Bool} (hx : xs.mapM id = some bs) : ys.mapM id = some bs := by
  induction h generalizing bs with
  | nil => simpa using hx
  | @cons x y xs ys hxy _ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, id] at hx ⊢
    cases hx' : x with
    | none => simp [hx'] at hx
    | some b =>
      cases hxs : xs.mapM id with
      | none => simp [hx', hxs] at hx
      | some cs =>
        simp [hx', hxs] at hx
        simp [hxy b hx', ih hxs, hx]

theorem strict_mono : Mono Verdict.strict := by
  intro v xs ys h b hb
  simp only [Verdict.strict] at hb ⊢
  cases hx : xs.mapM id with
  | none => simp [hx] at hb
  | some bs => rw [hx] at hb; rw [mapM_id_forall₂ h hx]; exact hb

theorem count_forall₂ {xs ys : List (Option Bool)} (h : PW xs ys) :
    xs.count (some true) ≤ ys.count (some true) ∧
      ys.count (some true) + ys.count none ≤ xs.count (some true) + xs.count none := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    cases x with
    | none => cases y with
      | none => simp; omega
      | some b => cases b <;> simp <;> omega
    | some b =>
      have := hxy b rfl
      subst this
      cases b <;> simp <;> omega

theorem countEarly_mono (lo : Nat) (hi : Option Nat) {t u t' u' : Nat} (ht : t ≤ t')
    (hu : t' + u' ≤ t + u) : OLe (Verdict.countEarly lo hi t u) (Verdict.countEarly lo hi t' u') := by
  intro b hb
  unfold Verdict.countEarly at hb ⊢
  cases hi with
  | none =>
    by_cases h1 : t + u < lo
    · have : t' + u' < lo := by omega
      simp_all
    · by_cases h2 : lo ≤ t
      · have h3 : ¬ t' + u' < lo := by omega
        have h4 : lo ≤ t' := by omega
        simp_all
      · simp_all
  | some m =>
    by_cases h1 : m < t ∨ t + u < lo
    · have : m < t' ∨ t' + u' < lo := by omega
      simp_all
    · by_cases h2 : lo ≤ t ∧ t + u ≤ m
      · have h3 : ¬ (m < t' ∨ t' + u' < lo) := by omega
        have h4 : lo ≤ t' ∧ t' + u' ≤ m := by omega
        simp_all
      · simp_all

theorem PW.length_eq {xs ys : List (Option Bool)} (h : PW xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem early_mono : Mono Verdict.early := by
  intro v xs ys h b hb
  cases v with
  | all =>
    obtain ⟨ht, hu⟩ := count_forall₂ h
    change Verdict.countEarly xs.length none _ _ = _ at hb
    change Verdict.countEarly ys.length none _ _ = _
    rw [← h.length_eq]
    exact countEarly_mono _ none ht hu b hb
  | count lo hi =>
    obtain ⟨ht, hu⟩ := count_forall₂ h
    exact countEarly_mono lo hi ht hu b hb
  | cond =>
    match xs, ys, h with
    | [c, t, e], [c', t', e'], .cons hc (.cons ht (.cons he .nil)) =>
      simp only [Verdict.early] at hb ⊢
      cases c with
      | none => simp at hb
      | some c =>
        rw [hc c rfl]
        cases c <;> simp at hb ⊢
        · exact he b hb
        · exact ht b hb
    | [], [], .nil => exact hb
    | [_], [_], .cons _ .nil => exact hb
    | [_, _], [_, _], .cons _ (.cons _ .nil) => exact hb
    | _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _, .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      exact hb

theorem countEarly_total (lo : Nat) (hi : Option Nat) (t : Nat) :
    Verdict.countEarly lo hi t 0 = some (decide (lo ≤ t) && hi.all (t ≤ ·)) := by
  unfold Verdict.countEarly
  cases hi with
  | none => by_cases h : t < lo <;> simp [h] <;> omega
  | some m => by_cases h1 : m < t <;> by_cases h2 : t < lo <;> simp [h1, h2] <;> omega

theorem count_map_some (bs : List Bool) :
    (bs.map some).count (some true) = bs.count true ∧ (bs.map some).count none = 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp_all

theorem early_total (v : Verdict) (bs : List Bool) :
    v.early (bs.map some) = some (v.total bs) := by
  cases v with
  | all =>
    change Verdict.countEarly _ none _ _ = _
    rw [(count_map_some bs).1, (count_map_some bs).2, countEarly_total, List.length_map]
    simp [Verdict.total]
  | count lo hi =>
    change Verdict.countEarly lo hi _ _ = _
    rw [(count_map_some bs).1, (count_map_some bs).2, countEarly_total]
    rfl
  | cond =>
    match bs with
    | [c, t, e] => cases c <;> rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem strict_le_early (v : Verdict) (xs : List (Option Bool)) :
    OLe (v.strict xs) (v.early xs) := by
  intro b hb
  simp only [Verdict.strict] at hb
  cases hx : xs.mapM id with
  | none => simp [hx] at hb
  | some bs =>
    simp [hx] at hb
    have : xs = bs.map some := by
      clear hb
      induction xs generalizing bs with
      | nil => simp at hx; simp [hx]
      | cons x xs ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, id] at hx
        cases x with
        | none => simp at hx
        | some c =>
          cases hxs : xs.mapM id with
          | none => simp [hxs] at hx
          | some cs => simp [hxs] at hx; subst hx; simp [ih cs hxs]
    subst this
    rw [early_total, hb]

theorem pw_of_completes {xs : List (Option Bool)} {bs : List Bool} (h : Verdict.Completes xs bs) :
    PW xs (bs.map some) := by
  induction h with
  | nil => exact .nil
  | known _ ih => exact .cons (OLe.refl _) ih
  | unknown _ ih => exact .cons (OLe.none _) ih

/-- An early verdict is the total verdict of every completion of the unknown answers. -/
theorem early_sound {v : Verdict} {xs : List (Option Bool)} {b : Bool}
    (h : v.early xs = some b) {bs : List Bool} (hc : PW xs (bs.map some)) :
    v.total bs = b := by
  have := early_mono v xs _ hc b h
  rw [early_total] at this
  exact Option.some.inj this

theorem forall₂_map {α : Type} {f g : α → Option Bool} (h : ∀ a, OLe (f a) (g a)) :
    ∀ xs : List α, PW (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (forall₂_map h xs)

theorem run_approx {c : Combine} (hc : Mono c) {r₁ r₂ : Schema → Inst L → Option Bool}
    (h : Approx r₁ r₂) (p : Plan L) : OLe (p.runWith c r₁) (p.runWith c r₂) :=
  hc p.verdict _ _ (forall₂_map (fun q => h q.1 q.2) p.queries)

theorem bind_approx {α : Type} (o : Option α) {f g : α → Option Bool} (h : ∀ a, OLe (f a) (g a)) :
    OLe (o.bind f) (o.bind g) := by
  cases o with
  | none => exact OLe.none _
  | some a => exact h a

theorem step_approx [DecidableEq L] {c : Combine} (hc : Mono c) (D : Dialect L) (doc : Document)
    {r₁ r₂ : Schema → Inst L → Option Bool} (h : Approx r₁ r₂) :
    Approx (stepWith c D doc r₁) (stepWith c D doc r₂) := by
  intro s v
  cases s with
  | bool b => exact OLe.refl _
  | obj ks =>
    exact hc _ _ _ (forall₂_map (fun k => bind_approx _ (run_approx hc h)) ks)

theorem evalWith_succ_approx [DecidableEq L] {c : Combine} (hc : Mono c) (D : Dialect L)
    (doc : Document) : ∀ n, Approx (evalWith c D doc n) (evalWith c D doc (n + 1))
  | 0 => fun _ _ => OLe.none _
  | n + 1 => step_approx hc D doc (evalWith_succ_approx hc D doc n)

theorem evalWith_mono [DecidableEq L] {c : Combine} (hc : Mono c) (D : Dialect L)
    (doc : Document) {n m : Nat} (hnm : n ≤ m) {s : Schema} {v : Inst L} {b : Bool}
    (h : evalWith c D doc n s v = some b) : evalWith c D doc m s v = some b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact evalWith_succ_approx hc D doc _ s v b ih

theorem eval_mono [DecidableEq L] (D : Dialect L) (doc : Document) {n m : Nat} (hnm : n ≤ m)
    {s : Schema} {v : Inst L} {b : Bool} (h : eval D doc n s v = some b) :
    eval D doc m s v = some b :=
  evalWith_mono early_mono D doc hnm h

theorem decides_unique [DecidableEq L] (D : Dialect L) (doc : Document) {s : Schema} {v : Inst L}
    {b c : Bool} (hb : Decides D doc s v b) (hc : Decides D doc s v c) : b = c := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨m, hm⟩ := hc
  have h₁ := eval_mono D doc (Nat.le_max_left n m) hn
  have h₂ := eval_mono D doc (Nat.le_max_right n m) hm
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Short-circuit evaluation decides at least what eager evaluation decides, identically. -/
theorem evalStrict_le_eval [DecidableEq L] (D : Dialect L) (doc : Document) :
    ∀ n, Approx (evalStrict D doc n) (eval D doc n)
  | 0 => fun _ _ => OLe.none _
  | n + 1 => by
    intro s v b hb
    have ih := evalStrict_le_eval D doc n
    -- first change the reading, then the answers
    have step₁ : OLe (stepWith Verdict.strict D doc (evalStrict D doc n) s v)
        (stepWith Verdict.early D doc (evalStrict D doc n) s v) := by
      cases s with
      | bool => exact OLe.refl _
      | obj ks =>
        simp only [stepWith]
        refine fun x hx => strict_le_early _ _ x ?_
        refine strict_mono _ _ _ (forall₂_map (fun k => bind_approx _ fun p => ?_) ks) x hx
        exact strict_le_early _ _
    exact step_approx early_mono D doc ih s v b (step₁ b hb)

end Silmaril.Proofs.Formats.JsonSchema
