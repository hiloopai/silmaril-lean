module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Env

/-!
# Proofs: absorbing trailing environment writes (Prop. 3.6 with `n = 1`, right end)

`⟦P⟧_{Λ;E} = ⟦P⟧_Λ ◁ ⟦E⟧*` for every list `E` of foreign global writes.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## List lemmas -/

theorem inr_suffix {α β : Type*} {A : List β} {B C D : List (α ⊕ β)}
    (h : B ++ A.map Sum.inr = C ++ D) (hD : ∃ a, Sum.inl a ∈ D) :
    ∃ D', D = D' ++ A.map Sum.inr ∧ B = C ++ D' := by
  have h' : A.reverse.map Sum.inr ++ B.reverse = D.reverse ++ C.reverse := by
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.map_reverse] using this
  obtain ⟨C', hC, hB⟩ := inr_prefix h' (by obtain ⟨a, ha⟩ := hD; exact ⟨a, by simpa using ha⟩)
  refine ⟨C'.reverse, ?_, ?_⟩
  · have := congrArg List.reverse hC
    simpa [List.reverse_append, List.map_reverse] using this
  · have := congrArg List.reverse hB
    simpa [List.reverse_append] using this

theorem inr_suffix_act {α β : Type*} {A L R : List β} {e : α} {B : List (α ⊕ β)}
    (h : L.map Sum.inr ++ Sum.inl e :: R.map Sum.inr = B ++ A.map Sum.inr) :
    ∃ R', R = R' ++ A ∧ B = L.map Sum.inr ++ Sum.inl e :: R'.map Sum.inr := by
  have h' : A.reverse.map Sum.inr ++ B.reverse =
      R.reverse.map Sum.inr ++ Sum.inl e :: L.reverse.map Sum.inr := by
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.map_reverse] using this.symm
  obtain ⟨L', hR, hB⟩ := inr_prefix_act h'
  refine ⟨L'.reverse, ?_, ?_⟩
  · have := congrArg List.reverse hR
    simpa [List.reverse_append] using this
  · have := congrArg List.reverse hB
    simpa [List.reverse_append, List.map_reverse] using this

theorem map_lift_eq_append_inr {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop}
    {Λ : List (Slot (P.induced D))} {E : List (Loc × Val)} {C : List (Slot P)}
    (h : Λ.map (Slot.lift D) = C ++ E.map Sum.inr) :
    ∃ Λ', Λ = Λ' ++ E.map Sum.inr ∧ Λ'.map (Slot.lift D) = C := by
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h
  refine ⟨m₁, ?_, h₁⟩
  congr 1
  clear h h₁
  induction E generalizing m₂ with
  | nil => simpa using h₂
  | cons w E ih =>
    rcases m₂ with _ | ⟨x, m₂⟩
    · simp at h₂
    · simp only [List.map_cons, List.cons.injEq] at h₂
      obtain ⟨hx, h₂⟩ := h₂
      rcases x with a | w'
      · cases hx
      · cases hx; simp [ih _ h₂]

theorem filterMap_parProj_append_inr {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (E : List (Loc × Val)) (Λ : List (Slot P)) :
    (Λ ++ E.map Sum.inr).filterMap (Slot.parProj D) =
      Λ.filterMap (Slot.parProj D) ++ E.map Sum.inr := by
  rw [List.filterMap_append]
  congr 1
  induction E with
  | nil => rfl
  | cons w E ih => simp only [List.map_cons, List.filterMap_cons]; rw [ih]; rfl

/-! ## Pointwise facts -/

/-- The initial value chosen for the merged environment footstep. -/
def envPick {α : Type w} (A₁ A₂ B₁ B₂ E₁ E₂ : Option α) : Option α :=
  if B₁.isSome then E₁ else if E₁.isSome then
    (A₁.or (if B₁.isSome then none else E₁)).or (A₂.or (if B₂.isSome then none else E₂))
  else none

theorem point_split_r {α : Type w} (A₁ A₂ B₁ B₂ E₁ E₂ B : Option α)
    (hE₁ : E₁.isSome = B.isSome) (hE₂ : E₂.isSome = B.isSome)
    (hb : B₁ = B₂ ∨ (B = none ∧ E₁ = none ∧ E₂ = none))
    (ok₁ : PC (B₁.or A₁) E₁) (ok₂ : PC (B₂.or A₂) E₂)
    (cσ : PC (A₁.or (if B₁.isSome then none else E₁)) (A₂.or (if B₂.isSome then none else E₂)))
    (cτ : PC (B.or B₁) (B.or B₂)) :
    PC A₁ A₂ ∧ PC B₁ B₂ ∧ (envPick A₁ A₂ B₁ B₂ E₁ E₂).isSome = E₁.isSome ∧
      PC ((B₁.or B₂).or (A₁.or A₂)) (envPick A₁ A₂ B₁ B₂ E₁ E₂) ∧
      (A₁.or A₂).or (if (B₁.or B₂).isSome then none else envPick A₁ A₂ B₁ B₂ E₁ E₂) =
        (A₁.or (if B₁.isSome then none else E₁)).or (A₂.or (if B₂.isSome then none else E₂)) ∧
      B.or (B₁.or B₂) = (B.or B₁).or (B.or B₂) := by
  unfold envPick
  cases A₁ <;> cases A₂ <;> cases B₁ <;> cases B₂ <;> cases E₁ <;> cases E₂ <;> cases B <;>
    simp_all [PC]

theorem point_join_r {α : Type w} (A₁ A₂ B₁ B₂ E B : Option α)
    (hE : E.isSome = B.isSome) (hb : B₁ = B₂ ∨ (B = none ∧ E = none))
    (cA : PC A₁ A₂) (ok : PC ((B₁.or B₂).or (A₁.or A₂)) E) :
    PC (B₁.or A₁) E ∧ PC (B₂.or A₂) E ∧
      PC (A₁.or (if B₁.isSome then none else E)) (A₂.or (if B₂.isSome then none else E)) ∧
      (A₁.or A₂).or (if (B₁.or B₂).isSome then none else E) =
        (A₁.or (if B₁.isSome then none else E)).or (A₂.or (if B₂.isSome then none else E)) ∧
      B.or (B₁.or B₂) = (B.or B₁).or (B.or B₂) := by
  cases A₁ <;> cases A₂ <;> cases B₁ <;> cases B₂ <;> cases E <;> cases B <;>
    simp_all [PC]

/-! ## Absorption -/

variable [DecidableEq Loc]

theorem final_or_buf {P Q : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {M : List (Slot Q)}
    {t₁ t₂ : Footstep Loc Val} (h₁ : FP P Λ t₁) (h₂ : FP Q M t₂)
    (hW : globalWrites Λ = globalWrites M) {E : List (Loc × Val)} {e : Footstep Loc Val}
    (he : e ∈ envFp E) (l : Locs Loc) :
    t₁.2 l = t₂.2 l ∨ (e.2 l = none ∧ e.1 l = none) := by
  cases l with
  | glob x => exact Or.inl (by rw [fp_final h₁ x, fp_final h₂ x, hW])
  | buf x => exact Or.inr ⟨((mem_envFp_iff E e).1 he).2.1 x, ((mem_envFp_iff E e).1 he).1 x⟩

/-- `⟦P⟧_{Λ;E} ⊆ ⟦P⟧_Λ ◁ ⟦E⟧*`. -/
theorem env_right_sub {P : Pomset.{u} (Act Loc Val)} {Λ' : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ' s) : ∀ (E : List (Loc × Val)) (Λ : List (Slot P)),
      Λ' = Λ ++ E.map Sum.inr → s ∈ seqFp (pomsetFp P Λ) (envFp E) := by
  induction h with
  | act P a ha L₁ L₂ s hs =>
    intro E Λ hΛ
    obtain ⟨R', rfl, rfl⟩ := inr_suffix_act hΛ
    rw [single_eq a ha]
    rw [envFp_append] at hs
    simp only [seqFp_assoc] at hs ⊢
    exact hs
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok _ ih₂ =>
    intro E Λ hΛ
    obtain ⟨a⟩ := nonempty h₂
    obtain ⟨D', hD', hB⟩ := inr_suffix hΛ.symm
      ⟨a.1, List.mem_map_of_mem (f := Slot.lift (fun e => ¬ D e)) (fp_mem h₂ a)⟩
    obtain ⟨Λ₂', rfl, hΛ₂'⟩ := map_lift_eq_append_inr hD'
    obtain ⟨t₂, ht₂, e, he, ok₂, rfl⟩ := ih₂ E Λ₂' rfl
    obtain ⟨ok₁₂, ok'⟩ := (seqOk_assoc s₁ t₂ e).2 ⟨ok₂, ok⟩
    refine ⟨s₁.seq t₂, ?_, e, he, ok', (seq_assoc s₁ t₂ e).symm⟩
    rw [hB, ← hΛ₂']
    exact FP.seq P D hD Λ₁ Λ₂' s₁ t₂ h₁ ht₂ ok₁₂
  | par P D hD Λ' s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro E Λ hΛ
    subst hΛ
    obtain ⟨t₁, ht₁, e₁, he₁, ok₁, rfl⟩ := ih₁ E _ (filterMap_parProj_append_inr D E Λ)
    obtain ⟨t₂, ht₂, e₂, he₂, ok₂, rfl⟩ := ih₂ E _ (filterMap_parProj_append_inr _ E Λ)
    have heq : e₂.2 = e₁.2 := env_final_eq he₂ he₁
    have hW : globalWrites (Λ.filterMap (Slot.parProj D)) =
        globalWrites (Λ.filterMap (Slot.parProj fun e => ¬ D e)) := by
      rw [globalWrites_parProj, globalWrites_parProj]
    have bufs : ∀ x, e₁.1 (.buf x) = none ∧ e₁.2 (.buf x) = none ∧ e₂.1 (.buf x) = none :=
      fun x => ⟨((mem_envFp_iff E e₁).1 he₁).1 x, ((mem_envFp_iff E e₁).1 he₁).2.1 x,
        ((mem_envFp_iff E e₂).1 he₂).1 x⟩
    have hb : ∀ l, t₁.2 l = t₂.2 l ∨ (e₁.2 l = none ∧ e₁.1 l = none ∧ e₂.1 l = none) := by
      intro l
      rcases final_or_buf ht₁ ht₂ hW he₁ l with h | ⟨h₁, h₂⟩
      · exact Or.inl h
      · right
        refine ⟨h₁, h₂, ?_⟩
        cases l with
        | glob x =>
          have := env_dom he₂ (.glob x); rw [heq, h₁] at this
          exact Option.not_isSome_iff_eq_none.1 (by simp [this])
        | buf x => exact (bufs x).2.2
    have pt : ∀ l, _ := fun l => point_split_r (t₁.1 l) (t₂.1 l) (t₁.2 l) (t₂.2 l) (e₁.1 l)
      (e₂.1 l) (e₁.2 l) (env_dom he₁ l) (by rw [env_dom he₂ l, heq])
      (by rcases hb l with h | ⟨h₁, h₂, h₃⟩
          · exact Or.inl h
          · exact Or.inr ⟨h₁, h₂, h₃⟩)
      (fun x y hx hy => ok₁ l x y (by rw [BState.upd_apply]; exact hx) hy)
      (fun x y hx hy => ok₂ l x y (by rw [BState.upd_apply]; exact hx) hy)
      (fun x y hx hy => c l x y hx hy)
      (fun x y hx hy => c' l x y (by rw [seq_snd_apply]; exact hx)
        (by rw [seq_snd_apply, heq]; exact hy))
    let ε : BState Loc Val := fun l =>
      envPick (t₁.1 l) (t₂.1 l) (t₁.2 l) (t₂.2 l) (e₁.1 l) (e₂.1 l)
    have he : ((ε, e₁.2) : Footstep Loc Val) ∈ envFp E := by
      obtain ⟨m₁, m₂, m₃, m₄⟩ := (mem_envFp_iff E e₁).1 he₁
      refine (mem_envFp_iff E _).2 ⟨fun x => ?_, m₂, fun x => ?_, m₄⟩
      · have h0 : (ε (.buf x)).isSome = false := by
          rw [show (ε (.buf x)).isSome = (e₁.1 (.buf x)).isSome from (pt (.buf x)).2.2.1, m₁ x]
          rfl
        change ε (.buf x) = none
        cases hε : ε (.buf x) with
        | none => rfl
        | some _ => rw [hε] at h0; cases h0
      · change (ε (.glob x)).isSome ↔ _
        rw [(pt (.glob x)).2.2.1, m₃ x]
    have zt₁ : Zeta t₁.1 := fun x a ha => z₁ x a (by
      rw [seq_fst_apply, (bufs x).1, ha]; rfl)
    have zt₂ : Zeta t₂.1 := fun x a ha => z₂ x a (by
      rw [seq_fst_apply, (bufs x).2.2, ha]; rfl)
    have zt₁' : Zeta t₁.2 := fun x a ha => z₁' x a (by
      rw [seq_snd_apply, (bufs x).2.1, ha]; rfl)
    have zt₂' : Zeta t₂.2 := fun x a ha => z₂' x a (by
      rw [seq_snd_apply, heq, (bufs x).2.1, ha]; rfl)
    have ht : FP P Λ (BState.union t₁.1 t₂.1, BState.union t₁.2 t₂.2) :=
      FP.par P D hD Λ t₁ t₂ ht₁ ht₂ zt₁ zt₁' zt₂ zt₂' (fun l => (pt l).1) (fun l => (pt l).2.1)
    refine ⟨_, ht, (ε, e₁.2), he, fun l x y hx hy => (pt l).2.2.2.1 x y
      (by rw [BState.upd_apply] at hx; exact hx) hy, Prod.ext (funext fun l => ?_)
      (funext fun l => ?_)⟩
    · change ((t₁.seq e₁).1 l).or ((t₂.seq e₂).1 l) = _
      rw [seq_fst_apply, seq_fst_apply, seq_fst_apply]
      exact ((pt l).2.2.2.2.1).symm
    · change ((t₁.seq e₁).2 l).or ((t₂.seq e₂).2 l) = _
      rw [seq_snd_apply, seq_snd_apply, seq_snd_apply, heq]
      exact ((pt l).2.2.2.2.2).symm

/-- `⟦P⟧_Λ ◁ ⟦E⟧* ⊆ ⟦P⟧_{Λ;E}`. -/
theorem env_right_sup {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {t : Footstep Loc Val}
    (h : FP P Λ t) : ∀ (E : List (Loc × Val)) (e : Footstep Loc Val), e ∈ envFp E →
      SeqOk t e → FP P (Λ ++ E.map Sum.inr) (t.seq e) := by
  induction h with
  | act P a ha L₁ L₂ t ht =>
    intro E e he ok
    have hs : t.seq e ∈ seqFp (seqFp (seqFp (envFp L₁) (P.label a).footprint) (envFp L₂))
        (envFp E) := ⟨t, ht, e, he, ok, rfl⟩
    have := FP.act P a ha L₁ (L₂ ++ E) (t.seq e) (by
      rw [envFp_append]; simp only [seqFp_assoc] at hs ⊢; exact hs)
    simpa [List.map_append, List.append_assoc] using this
  | seq P D hD Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok₁₂ _ ih₂ =>
    intro E e he ok
    obtain ⟨ok₂, ok'⟩ := (seqOk_assoc t₁ t₂ e).1 ⟨ok₁₂, ok⟩
    have := FP.seq P D hD Λ₁ (Λ₂ ++ E.map Sum.inr) t₁ (t₂.seq e) h₁ (ih₂ E e he ok₂) ok'
    rw [List.map_append, map_inr_lift, ← List.append_assoc, ← seq_assoc] at this
    exact this
  | par P D hD Λ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro E e he ok
    have hW : globalWrites (Λ.filterMap (Slot.parProj D)) =
        globalWrites (Λ.filterMap (Slot.parProj fun e => ¬ D e)) := by
      rw [globalWrites_parProj, globalWrites_parProj]
    have pt : ∀ l, _ := fun l => point_join_r (t₁.1 l) (t₂.1 l) (t₁.2 l) (t₂.2 l) (e.1 l)
      (e.2 l) (env_dom he l) (final_or_buf h₁ h₂ hW he l) (c l)
      (fun x y hx hy => ok l x y (by rw [BState.upd_apply]; exact hx) hy)
    have ok₁ : SeqOk t₁ e := fun l x y hx hy => (pt l).1 x y
      (by rw [BState.upd_apply] at hx; exact hx) hy
    have ok₂ : SeqOk t₂ e := fun l x y hx hy => (pt l).2.1 x y
      (by rw [BState.upd_apply] at hx; exact hx) hy
    have f₁ := ih₁ E e he ok₁
    have f₂ := ih₂ E e he ok₂
    rw [← filterMap_parProj_append_inr] at f₁ f₂
    have bufs : ∀ x, e.1 (.buf x) = none ∧ e.2 (.buf x) = none :=
      fun x => ⟨((mem_envFp_iff E e).1 he).1 x, ((mem_envFp_iff E e).1 he).2.1 x⟩
    have zs : ∀ (a : Footstep Loc Val), Zeta a.1 → Zeta (a.seq e).1 := fun a za x b hb =>
      za x b (by rw [seq_fst_apply, (bufs x).1] at hb; simpa using hb)
    have zs' : ∀ (a : Footstep Loc Val), Zeta a.2 → Zeta (a.seq e).2 := fun a za x b hb =>
      za x b (by rw [seq_snd_apply, (bufs x).2] at hb; simpa using hb)
    have := FP.par P D hD (Λ ++ E.map Sum.inr) (t₁.seq e) (t₂.seq e) f₁ f₂ (zs _ z₁)
      (zs' _ z₁') (zs _ z₂) (zs' _ z₂')
      (fun l x y hx hy => (pt l).2.2.1 x y (by rw [seq_fst_apply] at hx; exact hx)
        (by rw [seq_fst_apply] at hy; exact hy))
      (compat_final f₁ f₂ (by rw [globalWrites_parProj, globalWrites_parProj])
        (zs' _ z₁') (zs' _ z₂'))
    convert this using 1
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
    · change _ = ((t₁.seq e).1 l).or ((t₂.seq e).1 l)
      rw [seq_fst_apply, seq_fst_apply, seq_fst_apply]
      exact (pt l).2.2.2.1
    · change _ = ((t₁.seq e).2 l).or ((t₂.seq e).2 l)
      rw [seq_snd_apply, seq_snd_apply, seq_snd_apply]
      exact (pt l).2.2.2.2

/-- Prop. 3.6, right end: `⟦P⟧_{Λ;E} = ⟦P⟧_Λ ◁ ⟦E⟧*`. -/
theorem env_right (P : Pomset.{u} (Act Loc Val)) (E : List (Loc × Val)) (Λ : List (Slot P)) :
    pomsetFp P (Λ ++ E.map Sum.inr) = seqFp (pomsetFp P Λ) (envFp E) := by
  ext s
  refine ⟨fun h => env_right_sub h E Λ rfl, ?_⟩
  rintro ⟨t, ht, e, he, ok, rfl⟩
  exact env_right_sup ht E e he ok

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
