module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Par

/-!
# Proofs: `n`-ary decompositions (Props. 3.6 and 3.8)

Prop. 3.6 for `n` sequential blocks and Prop. 3.8 for `n` parallel blocks of
`P↾S`, by induction on the number of blocks with `FPR.cut` and `FPR.par_split`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}


theorem blockEnv_events {P : Pomset.{u} (Act Loc Val)}
    (bs : List ((P.E → Prop) × List (Slot P) × List (Loc × Val)))
    (hev : ∀ b ∈ bs, ∀ a, .inl a ∈ b.2.1 → b.1 a) (a : P.E) (ha : .inl a ∈ blockEnv bs) :
    ∃ b ∈ bs, b.1 a := by
  induction bs with
  | nil => simp [blockEnv] at ha
  | cons b bs ih =>
    obtain ⟨T, Λ, E⟩ := b
    simp only [blockEnv, List.mem_append, List.mem_map, reduceCtorEq, and_false,
      exists_false, false_or] at ha
    rcases ha with h | h
    · exact ⟨_, List.mem_cons_self, hev _ List.mem_cons_self a h⟩
    · obtain ⟨b, hb, hb'⟩ := ih (fun b hb => hev b (List.mem_cons_of_mem _ hb)) h
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

variable [DecidableEq Loc]

/-- Prop. 3.6 for `n ≥ 1` ordered nonempty blocks covering `P↾S`. -/
theorem fpr_blocks {P : Pomset.{u} (Act Loc Val)} :
    ∀ (bs : List ((P.E → Prop) × List (Slot P) × List (Loc × Val))) (S : P.E → Prop),
      bs ≠ [] → (∀ b ∈ bs, ∃ a, b.1 a) →
      (bs.map (·.1)).Pairwise (fun T T' => ∀ a b, T a → T' b → P.lt a b) →
      (∀ a, S a ↔ ∃ b ∈ bs, b.1 a) → (∀ b ∈ bs, ∀ a, .inl a ∈ b.2.1 → b.1 a) →
      ∀ (E₀ : List (Loc × Val)) (s : Footstep Loc Val),
        FPR P S (E₀.map .inr ++ blockEnv bs) s ↔ s ∈ seqFp (envFp E₀) (blockFp P bs)
  | [], _, h, _, _, _, _, _, _ => absurd rfl h
  | [(T, Λ, E)], S, _, _, _, hS, _, E₀, s => by
    have hST : ∀ a, S a ↔ T a := fun a => by simp [hS a]
    have hS' : S = T := funext fun a => propext (hST a)
    subst hS'
    have hr : {t | FPR P S (Λ ++ E.map Sum.inr) t} = seqFp {t | FPR P S Λ t} (envFp E) := by
      ext t; exact fpr_env_right E Λ t
    simp only [blockEnv, List.append_nil]
    rw [fpr_env_left, hr]
    simp only [blockFp, seqFp_unitFp]
  | (T, Λ, E) :: b' :: rest, S, _, hne, hord, hS, hev, E₀, s => by
    have hord' := List.pairwise_cons.1 hord
    have later : ∀ c ∈ b' :: rest, ∀ a, c.1 a → ¬ T a := by
      intro c hc a hca hTa
      exact P.lt_irrefl a (hord'.1 c.1 (List.mem_map_of_mem hc) a a hTa hca)
    have hTS : ∀ a, T a → S a := fun a ha => (hS a).2 ⟨_, List.mem_cons_self, ha⟩
    have hcut : ∀ a b, T a → S b → ¬ T b → P.lt a b := by
      intro a b ha hb hnb
      obtain ⟨c, hc, hcb⟩ := (hS b).1 hb
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd hcb hnb
      · exact hord'.1 c.1 (List.mem_map_of_mem hc) a b ha hcb
    have hrest : ∀ a, (S a ∧ ¬ T a) ↔ ∃ c ∈ b' :: rest, c.1 a := by
      intro a
      constructor
      · rintro ⟨ha, hna⟩
        obtain ⟨c, hc, hca⟩ := (hS a).1 ha
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hca hna
        · exact ⟨c, hc, hca⟩
      · rintro ⟨c, hc, hca⟩
        exact ⟨(hS a).2 ⟨c, List.mem_cons_of_mem _ hc, hca⟩, later c hc a hca⟩
    obtain ⟨c, hcb⟩ := hne b' (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := fpr_blocks (b' :: rest) (fun a => S a ∧ ¬ T a) (List.cons_ne_nil _ _)
      (fun b hb => hne b (List.mem_cons_of_mem _ hb)) hord'.2 hrest
      (fun b hb => hev b (List.mem_cons_of_mem _ hb)) []
    have hΛ : E₀.map Sum.inr ++ blockEnv ((T, Λ, E) :: b' :: rest) =
        (E₀.map Sum.inr ++ (Λ ++ E.map Sum.inr)) ++ ([].map Sum.inr ++ blockEnv (b' :: rest)) := by
      simp [blockEnv]
    have hr : {t | FPR P T (Λ ++ E.map Sum.inr) t} = seqFp {t | FPR P T Λ t} (envFp E) := by
      ext t; exact fpr_env_right E Λ t
    have first : ∀ t, FPR P T (E₀.map Sum.inr ++ (Λ ++ E.map Sum.inr)) t ↔
        t ∈ seqFp (envFp E₀) (seqFp {t | FPR P T Λ t} (envFp E)) := by
      intro t; rw [fpr_env_left, hr]
    rw [hΛ]
    constructor
    · intro h
      obtain ⟨t₁, t₂, f₁, f₂, ok, rfl⟩ := fpr_cut h T hTS hcut
        ⟨_, (hne _ List.mem_cons_self).choose_spec⟩ ⟨c, (hS c).2 ⟨b', by simp, hcb⟩,
          later b' List.mem_cons_self c hcb⟩ _ _ rfl
        (fun a ha => by
          simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
            false_or, or_false] at ha
          exact hev _ List.mem_cons_self a ha)
        (fun a ha => by
          simp only [List.map_nil, List.nil_append] at ha
          obtain ⟨d, hd, hda⟩ := blockEnv_events _ (fun b hb => hev b (List.mem_cons_of_mem _ hb))
            a ha
          exact later d hd a hda)
      have g₁ := (first t₁).1 f₁
      have g₂ := (ih t₂).1 f₂
      change t₂ ∈ seqFp unitFp _ at g₂
      rw [unitFp_seqFp] at g₂
      have : t₁.seq t₂ ∈ seqFp (seqFp (envFp E₀) (seqFp {t | FPR P T Λ t} (envFp E)))
          (blockFp P (b' :: rest)) := ⟨t₁, g₁, t₂, g₂, ok, rfl⟩
      simp only [blockFp, seqFp_assoc] at this ⊢
      exact this
    · intro h
      have h' : s ∈ seqFp (seqFp (envFp E₀) (seqFp {t | FPR P T Λ t} (envFp E)))
          (blockFp P (b' :: rest)) := by
        simp only [blockFp, seqFp_assoc] at h ⊢; exact h
      obtain ⟨t₁, g₁, t₂, g₂, ok, rfl⟩ := h'
      refine FPR.seq S T hTS hcut _ _ t₁ t₂ ((first t₁).2 g₁) ((ih t₂).2 ?_) ok
      change t₂ ∈ seqFp unitFp _
      rw [unitFp_seqFp]; exact g₂

theorem parBlocks_proj {P : Pomset.{u} (Act Loc Val)} (R : P.E → Prop) (Λ : List (Slot P)) :
    ∀ (Ts : List (P.E → Prop)), (∀ T ∈ Ts, ∀ a, T a → R a) →
      parBlocks P (Λ.filterMap (Slot.relProj R)) Ts = parBlocks P Λ Ts
  | [], _ => rfl
  | [T], h => by
    simp only [parBlocks]; rw [relProj_comp T R (h T List.mem_cons_self)]
  | T :: T' :: rest, h => by
    simp only [parBlocks]
    rw [relProj_comp T R (h T List.mem_cons_self),
      parBlocks_proj R Λ (T' :: rest) fun U hU => h U (List.mem_cons_of_mem _ hU)]

/-- Prop. 3.8 for `n ≥ 1` pairwise unrelated nonempty blocks covering `P↾S`. -/
theorem fpr_par_blocks {P : Pomset.{u} (Act Loc Val)} :
    ∀ (Ts : List (P.E → Prop)) (S : P.E → Prop) (Λ : List (Slot P)), Ts ≠ [] →
      (∀ T ∈ Ts, ∃ a, T a) →
      Ts.Pairwise (fun T T' => ∀ a b, T a → T' b → a ≠ b ∧ ¬ P.lt a b ∧ ¬ P.lt b a) →
      (∀ a, S a ↔ ∃ T ∈ Ts, T a) → (∀ a, .inl a ∈ Λ → S a) →
      ∀ s : Footstep Loc Val, FPR P S Λ s ↔ s ∈ parBlocks P Λ Ts
  | [], _, _, h, _, _, _, _, _ => absurd rfl h
  | [T], S, Λ, _, _, _, hS, hΛ, s => by
    have hS' : S = T := funext fun a => propext (by simp [hS a])
    subst hS'
    simp only [parBlocks, Set.mem_ofPred_eq]
    rw [relProj_self S hΛ]
  | T :: T' :: rest, S, Λ, _, hne, hpw, hS, hΛ, s => by
    have hpw' := List.pairwise_cons.1 hpw
    have hTS : ∀ a, T a → S a := fun a ha => (hS a).2 ⟨T, List.mem_cons_self, ha⟩
    have later : ∀ U ∈ T' :: rest, ∀ a, U a → ¬ T a := fun U hU a ha hTa =>
      (hpw'.1 U hU a a hTa ha).1 rfl
    have hrest : ∀ a, (S a ∧ ¬ T a) ↔ ∃ U ∈ T' :: rest, U a := by
      intro a
      constructor
      · rintro ⟨ha, hna⟩
        obtain ⟨U, hU, hUa⟩ := (hS a).1 ha
        rcases List.mem_cons.1 hU with rfl | hU
        · exact absurd hUa hna
        · exact ⟨U, hU, hUa⟩
      · rintro ⟨U, hU, hUa⟩
        exact ⟨(hS a).2 ⟨U, List.mem_cons_of_mem _ hU, hUa⟩, later U hU a hUa⟩
    have hsplit : ∀ a b, T a → S b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a := by
      intro a b ha hb hnb
      obtain ⟨U, hU, hUb⟩ := (hrest b).1 ⟨hb, hnb⟩
      exact (hpw'.1 U hU a b ha hUb).2
    obtain ⟨c, hc⟩ := hne T' (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := fpr_par_blocks (T' :: rest) (fun a => S a ∧ ¬ T a)
      (Λ.filterMap (Slot.relProj fun a => S a ∧ ¬ T a)) (List.cons_ne_nil _ _)
      (fun U hU => hne U (List.mem_cons_of_mem _ hU)) hpw'.2 hrest (relProj_sub _ Λ)
    have hproj := parBlocks_proj (fun a => S a ∧ ¬ T a) Λ (T' :: rest)
      (fun U hU a ha => (hrest a).2 ⟨U, hU, ha⟩)
    simp only [parBlocks]
    constructor
    · intro h
      obtain ⟨t₁, t₂, f₁, f₂, z₁, z₁', z₂, z₂', cσ, cτ, rfl⟩ := fpr_par_split h T hTS hsplit
        (hne T List.mem_cons_self) ⟨c, (hrest c).2 ⟨T', List.mem_cons_self, hc⟩⟩
      refine ⟨t₁, f₁, t₂, ?_, z₁, z₁', z₂, z₂', cσ, cτ, rfl⟩
      rw [← hproj]; exact (ih t₂).1 f₂
    · rintro ⟨t₁, f₁, t₂, f₂, z₁, z₁', z₂, z₂', cσ, cτ, rfl⟩
      rw [← hproj] at f₂
      exact FPR.par S T hTS hsplit Λ hΛ t₁ t₂ f₁ ((ih t₂).2 f₂) z₁ z₁' z₂ z₂' cσ cτ

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
