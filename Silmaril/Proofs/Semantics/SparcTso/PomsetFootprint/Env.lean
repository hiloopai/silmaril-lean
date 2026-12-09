module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Final
public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic

/-!
# Proofs: absorbing leading environment writes (Prop. 3.6 with `n = 1`, left end)

`⟦P⟧_{E;Λ} = ⟦E⟧* ◁ ⟦P⟧_Λ` for every list `E` of foreign global writes.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## List lemmas -/

theorem inr_prefix {α β : Type*} {A : List β} {B C D : List (α ⊕ β)}
    (h : A.map Sum.inr ++ B = C ++ D) (hC : ∃ a, Sum.inl a ∈ C) :
    ∃ C', C = A.map Sum.inr ++ C' ∧ B = C' ++ D := by
  induction A generalizing C with
  | nil => exact ⟨C, rfl, h⟩
  | cons w A ih =>
    rcases C with _ | ⟨c, C⟩
    · obtain ⟨a, ha⟩ := hC; simp at ha
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨C', rfl, rfl⟩ := ih h (by
        obtain ⟨a, ha⟩ := hC
        exact ⟨a, by simpa using ha⟩)
      exact ⟨C', rfl, rfl⟩

theorem inr_prefix_act {α β : Type*} {A L R : List β} {e : α} {B : List (α ⊕ β)}
    (h : A.map Sum.inr ++ B = L.map Sum.inr ++ Sum.inl e :: R.map Sum.inr) :
    ∃ L', L = A ++ L' ∧ B = L'.map Sum.inr ++ Sum.inl e :: R.map Sum.inr := by
  induction A generalizing L with
  | nil => exact ⟨L, rfl, h⟩
  | cons w A ih =>
    rcases L with _ | ⟨w', L⟩
    · simp at h
    · simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨L', rfl, rfl⟩ := ih h
      exact ⟨L', rfl, rfl⟩

theorem map_lift_eq_inr_append {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop}
    {Λ : List (Slot (P.induced D))} {E : List (Loc × Val)} {C : List (Slot P)}
    (h : Λ.map (Slot.lift D) = E.map Sum.inr ++ C) :
    ∃ Λ', Λ = E.map Sum.inr ++ Λ' ∧ Λ'.map (Slot.lift D) = C := by
  induction E generalizing Λ with
  | nil => exact ⟨Λ, rfl, h⟩
  | cons w E ih =>
    rcases Λ with _ | ⟨x, Λ⟩
    · simp at h
    · simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hx, h⟩ := h
      obtain ⟨Λ', rfl, rfl⟩ := ih h
      rcases x with a | w'
      · cases hx
      · cases hx; exact ⟨Λ', rfl, rfl⟩

theorem filterMap_parProj_inr {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (E : List (Loc × Val)) (Λ : List (Slot P)) :
    (E.map Sum.inr ++ Λ).filterMap (Slot.parProj D) = E.map Sum.inr ++ Λ.filterMap (Slot.parProj D) := by
  rw [List.filterMap_append, List.filterMap_map]
  congr 1
  induction E with
  | nil => rfl
  | cons w E ih => simp only [List.map_cons, List.filterMap_cons]; rw [← ih]; rfl

/-! ## Pointwise facts for the `Par` case -/

/-- Pointwise consistency of optional values. -/
def PC {α : Type w} (a b : Option α) : Prop := ∀ x y, a = some x → b = some y → x = y

theorem point_split {α : Type w} (E₁ E₂ B A₁ A₂ B₁ B₂ : Option α)
    (hE₁ : E₁.isSome = B.isSome) (hE₂ : E₂.isSome = B.isSome)
    (ok₁ : PC (B.or E₁) A₁) (ok₂ : PC (B.or E₂) A₂)
    (cσ : PC (E₁.or (if B.isSome then none else A₁)) (E₂.or (if B.isSome then none else A₂)))
    (cτ : PC (B₁.or B) (B₂.or B)) :
    PC A₁ A₂ ∧ PC B₁ B₂ ∧ PC (B.or E₁) (A₁.or A₂) ∧
      E₁.or (if B.isSome then none else A₁.or A₂) =
        (E₁.or (if B.isSome then none else A₁)).or (E₂.or (if B.isSome then none else A₂)) ∧
      (B₁.or B₂).or B = (B₁.or B).or (B₂.or B) := by
  cases E₁ <;> cases E₂ <;> cases B <;> cases A₁ <;> cases A₂ <;> cases B₁ <;> cases B₂ <;>
    simp_all [PC]

theorem point_join {α : Type w} (E B A₁ A₂ B₁ B₂ : Option α)
    (hE : E.isSome = B.isSome) (hB : B.isSome → B₁ = B₂) (cA : PC A₁ A₂) :
    PC (E.or (if B.isSome then none else A₁)) (E.or (if B.isSome then none else A₂)) ∧
      E.or (if B.isSome then none else A₁.or A₂) =
        (E.or (if B.isSome then none else A₁)).or (E.or (if B.isSome then none else A₂)) ∧
      (B₁.or B₂).or B = (B₁.or B).or (B₂.or B) := by
  cases E <;> cases B <;> cases A₁ <;> cases A₂ <;> cases B₁ <;> cases B₂ <;> simp_all [PC]

/-! ## Environment footsteps -/

theorem seq_fst_apply (a b : Footstep Loc Val) (l : Locs Loc) :
    (a.seq b).1 l = (a.1 l).or (if (a.2 l).isSome then none else b.1 l) := rfl

theorem seq_snd_apply (a b : Footstep Loc Val) (l : Locs Loc) :
    (a.seq b).2 l = (b.2 l).or (a.2 l) := BState.upd_apply _ _ l

theorem map_inr_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) (E : List (Loc × Val)) :
    (E.map (Sum.inr : Loc × Val → Slot (P.induced D))).map (Slot.lift D) = E.map Sum.inr := by
  rw [List.map_map]; rfl

variable [DecidableEq Loc]

theorem env_dom {E : List (Loc × Val)} {e : Footstep Loc Val} (he : e ∈ envFp E)
    (l : Locs Loc) : (e.1 l).isSome = (e.2 l).isSome :=
  Bool.eq_iff_iff.2 (Set.ext_iff.1 (envFp_dom_eq he) l)

theorem env_final_eq {E : List (Loc × Val)} {e e' : Footstep Loc Val} (he : e ∈ envFp E)
    (he' : e' ∈ envFp E) : e.2 = e'.2 := by
  funext l
  cases l with
  | glob x => rw [((mem_envFp_iff E e).1 he).2.2.2 x, ((mem_envFp_iff E e').1 he').2.2.2 x]
  | buf x => rw [((mem_envFp_iff E e).1 he).2.1 x, ((mem_envFp_iff E e').1 he').2.1 x]

/-- `⟦P⟧_{E;Λ} ⊆ ⟦E⟧* ◁ ⟦P⟧_Λ`. -/
theorem env_left_sub {P : Pomset.{u} (Act Loc Val)} {Λ' : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ' s) : ∀ (E : List (Loc × Val)) (Λ : List (Slot P)),
      Λ' = E.map Sum.inr ++ Λ → s ∈ seqFp (envFp E) (pomsetFp P Λ) := by
  induction h with
  | act P a ha L₁ L₂ s hs =>
    intro E Λ hΛ
    obtain ⟨L', rfl, rfl⟩ := inr_prefix_act hΛ.symm
    rw [single_eq a ha]
    rw [envFp_append] at hs
    simp only [seqFp_assoc] at hs ⊢
    exact hs
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok ih₁ _ =>
    intro E Λ hΛ
    obtain ⟨a⟩ := nonempty h₁
    obtain ⟨C', hC, hB⟩ := inr_prefix hΛ.symm
      ⟨a.1, List.mem_map_of_mem (f := Slot.lift D) (fp_mem h₁ a)⟩
    obtain ⟨Λ₁', rfl, hΛ₁'⟩ := map_lift_eq_inr_append hC
    obtain ⟨e, he, t₁, ht₁, ok₁, rfl⟩ := ih₁ E Λ₁' rfl
    obtain ⟨ok₁₂, ok'⟩ := (seqOk_assoc e t₁ s₂).1 ⟨ok₁, ok⟩
    refine ⟨e, he, t₁.seq s₂, ?_, ok', seq_assoc e t₁ s₂⟩
    rw [hB, ← hΛ₁']
    exact FP.seq P D hD Λ₁' Λ₂ t₁ s₂ ht₁ h₂ ok₁₂
  | par P D hD Λ' s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro E Λ hΛ
    subst hΛ
    obtain ⟨e₁, he₁, t₁, ht₁, ok₁, rfl⟩ := ih₁ E _ (filterMap_parProj_inr D E Λ)
    obtain ⟨e₂, he₂, t₂, ht₂, ok₂, rfl⟩ := ih₂ E _ (filterMap_parProj_inr _ E Λ)
    have heq : e₂.2 = e₁.2 := env_final_eq he₂ he₁
    have pt : ∀ l, _ := fun l => point_split (e₁.1 l) (e₂.1 l) (e₁.2 l) (t₁.1 l) (t₂.1 l)
      (t₁.2 l) (t₂.2 l) (env_dom he₁ l) (by rw [env_dom he₂ l, heq])
      (fun x y hx hy => ok₁ l x y (by rw [BState.upd_apply]; exact hx) hy)
      (fun x y hx hy => ok₂ l x y (by rw [BState.upd_apply, heq]; exact hx) hy)
      (fun x y hx hy => c l x y hx (by rw [seq_fst_apply, heq]; exact hy))
      (fun x y hx hy => c' l x y (by rw [seq_snd_apply]; exact hx)
        (by rw [seq_snd_apply, heq]; exact hy))
    have bufs : ∀ x, e₁.1 (.buf x) = none ∧ e₁.2 (.buf x) = none ∧ e₂.1 (.buf x) = none :=
      fun x => ⟨((mem_envFp_iff E e₁).1 he₁).1 x, ((mem_envFp_iff E e₁).1 he₁).2.1 x,
        ((mem_envFp_iff E e₂).1 he₂).1 x⟩
    have zt₁ : Zeta t₁.1 := fun x a ha => z₁ x a (by
      rw [seq_fst_apply, (bufs x).1, (bufs x).2.1]; simpa using ha)
    have zt₂ : Zeta t₂.1 := fun x a ha => z₂ x a (by
      rw [seq_fst_apply, (bufs x).2.2, heq, (bufs x).2.1]; simpa using ha)
    have zt₁' : Zeta t₁.2 := fun x a ha => z₁' x a (by rw [seq_snd_apply, ha]; rfl)
    have zt₂' : Zeta t₂.2 := fun x a ha => z₂' x a (by rw [seq_snd_apply, ha]; rfl)
    have ht : FP P Λ (BState.union t₁.1 t₂.1, BState.union t₁.2 t₂.2) :=
      FP.par P D hD Λ t₁ t₂ ht₁ ht₂ zt₁ zt₁' zt₂ zt₂' (fun l => (pt l).1) (fun l => (pt l).2.1)
    refine ⟨e₁, he₁, _, ht, fun l x y hx hy => (pt l).2.2.1 x y (by rwa [BState.upd_apply] at hx) hy,
      Prod.ext (funext fun l => ?_) (funext fun l => ?_)⟩
    · change ((e₁.seq t₁).1 l).or ((e₂.seq t₂).1 l) = _
      rw [seq_fst_apply, seq_fst_apply, seq_fst_apply, heq]
      exact ((pt l).2.2.2.1).symm
    · change ((e₁.seq t₁).2 l).or ((e₂.seq t₂).2 l) = _
      rw [seq_snd_apply, seq_snd_apply, seq_snd_apply, heq]
      exact ((pt l).2.2.2.2).symm

/-- `⟦E⟧* ◁ ⟦P⟧_Λ ⊆ ⟦P⟧_{E;Λ}`. -/
theorem env_left_sup {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {t : Footstep Loc Val}
    (h : FP P Λ t) : ∀ (E : List (Loc × Val)) (e : Footstep Loc Val), e ∈ envFp E →
      SeqOk e t → FP P (E.map Sum.inr ++ Λ) (e.seq t) := by
  induction h with
  | act P a ha L₁ L₂ t ht =>
    intro E e he ok
    have hs : e.seq t ∈ seqFp (envFp E) (seqFp (seqFp (envFp L₁) (P.label a).footprint)
        (envFp L₂)) := ⟨e, he, t, ht, ok, rfl⟩
    have := FP.act P a ha (E ++ L₁) L₂ (e.seq t) (by
      rw [envFp_append]; simp only [seqFp_assoc] at hs ⊢; exact hs)
    simpa [List.map_append, List.append_assoc] using this
  | seq P D hD Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok₁₂ ih₁ _ =>
    intro E e he ok
    obtain ⟨ok₁, ok'⟩ := (seqOk_assoc e t₁ t₂).2 ⟨ok₁₂, ok⟩
    have := FP.seq P D hD (E.map Sum.inr ++ Λ₁) Λ₂ (e.seq t₁) t₂ (ih₁ E e he ok₁) h₂ ok'
    rw [List.map_append, map_inr_lift, List.append_assoc, seq_assoc] at this
    exact this
  | par P D hD Λ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro E e he ok
    have ok₁ : SeqOk e t₁ := fun l x y hx hy => ok l x y hx (by
      change (t₁.1 l).or (t₂.1 l) = some y; rw [hy]; rfl)
    have ok₂ : SeqOk e t₂ := fun l x y hx hy => ok l x y hx (by
      change (t₁.1 l).or (t₂.1 l) = some y
      cases h : t₁.1 l with
      | none => rw [hy]; rfl
      | some b => rw [c l b y h hy]; rfl)
    have f₁ := ih₁ E e he ok₁
    have f₂ := ih₂ E e he ok₂
    rw [← filterMap_parProj_inr] at f₁ f₂
    have hB : ∀ l, (e.2 l).isSome → t₁.2 l = t₂.2 l := by
      intro l hl
      cases l with
      | glob x => rw [fp_final h₁ x, fp_final h₂ x, globalWrites_parProj, globalWrites_parProj]
      | buf x => rw [((mem_envFp_iff E e).1 he).2.1 x] at hl; cases hl
    have pt : ∀ l, _ := fun l => point_join (e.1 l) (e.2 l) (t₁.1 l) (t₂.1 l) (t₁.2 l)
      (t₂.2 l) (env_dom he l) (hB l) (c l)
    have bufs : ∀ x, e.1 (.buf x) = none ∧ e.2 (.buf x) = none :=
      fun x => ⟨((mem_envFp_iff E e).1 he).1 x, ((mem_envFp_iff E e).1 he).2.1 x⟩
    have zs : ∀ (a : Footstep Loc Val), Zeta a.1 → Zeta (e.seq a).1 := fun a za x b hb =>
      za x b (by rw [seq_fst_apply, (bufs x).1, (bufs x).2] at hb; simpa using hb)
    have zs' : ∀ (a : Footstep Loc Val), Zeta a.2 → Zeta (e.seq a).2 := fun a za x b hb =>
      za x b (by rw [seq_snd_apply, (bufs x).2] at hb; simpa using hb)
    have := FP.par P D hD (E.map Sum.inr ++ Λ) (e.seq t₁) (e.seq t₂) f₁ f₂ (zs _ z₁)
      (zs' _ z₁') (zs _ z₂) (zs' _ z₂') (fun l => (pt l).1)
      (compat_final f₁ f₂ (by rw [globalWrites_parProj, globalWrites_parProj])
        (zs' _ z₁') (zs' _ z₂'))
    convert this using 1
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
    · change _ = ((e.seq t₁).1 l).or ((e.seq t₂).1 l)
      rw [seq_fst_apply, seq_fst_apply, seq_fst_apply]
      exact (pt l).2.1
    · change _ = ((e.seq t₁).2 l).or ((e.seq t₂).2 l)
      rw [seq_snd_apply, seq_snd_apply, seq_snd_apply]
      exact (pt l).2.2

/-- Prop. 3.6, left end: `⟦P⟧_{E;Λ} = ⟦E⟧* ◁ ⟦P⟧_Λ`. -/
theorem env_left (P : Pomset.{u} (Act Loc Val)) (E : List (Loc × Val)) (Λ : List (Slot P)) :
    pomsetFp P (E.map Sum.inr ++ Λ) = seqFp (envFp E) (pomsetFp P Λ) := by
  ext s
  refine ⟨fun h => env_left_sub h E Λ rfl, ?_⟩
  rintro ⟨e, he, t, ht, ok, rfl⟩
  exact env_left_sup ht E e he ok

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
