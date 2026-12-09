module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Rel
public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.EnvRight

/-!
# Proofs: decomposition along a sequential cut (Prop. 3.6)

For a proper cut `T` of `P↾S` and an environment `Λ = Λ₁;Λ₂` whose events
before and after the split are the `T`- and `¬T`-events,
`⟦P↾S⟧_Λ = ⟦P↾T⟧_{Λ₁} ◁ ⟦P↾(S∧¬T)⟧_{Λ₂}`. A derivation may cut `P` elsewhere; cuts
are nested, so the proof re-associates through the intermediate cut and moves
foreign writes between neighbours with `⟦E⟧*`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem eq_map_inr_of_no_inl {α β : Type*} (c : List (α ⊕ β)) (h : ∀ a, Sum.inl a ∉ c) :
    ∃ E : List β, c = E.map Sum.inr := by
  induction c with
  | nil => exact ⟨[], rfl⟩
  | cons x c ih =>
    obtain ⟨E, rfl⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases x with a | w
    · exact absurd (List.mem_cons_self) (h a)
    · exact ⟨w :: E, rfl⟩

variable [DecidableEq Loc]

theorem fpr_nonempty {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) : ∃ a, S a := by
  obtain ⟨_, _, f⟩ := fpr_to_fp h
  obtain ⟨a⟩ := nonempty f
  exact ⟨a.1, a.2⟩

theorem fpr_mem {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) (a : P.E) (ha : S a) : .inl a ∈ Λ := by
  obtain ⟨Λ', rfl, f⟩ := fpr_to_fp h
  exact List.mem_map_of_mem (f := Slot.lift S) (fp_mem f ⟨a, ha⟩)

theorem fpr_iff {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} :
    FPR P S Λ s ↔ ∃ Λ' : List (Slot (P.induced S)), Λ = Λ'.map (Slot.lift S) ∧
      FP (P.induced S) Λ' s :=
  ⟨fpr_to_fp, fun ⟨Λ', h, f⟩ => h ▸ (fp_iff_fpr S Λ' s).1 f⟩

theorem fpr_env_left {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} (E : List (Loc × Val))
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FPR P S (E.map Sum.inr ++ Λ) s ↔ s ∈ seqFp (envFp E) {t | FPR P S Λ t} := by
  rw [fpr_iff]
  constructor
  · rintro ⟨X, hX, f⟩
    obtain ⟨Λ', rfl, hΛ'⟩ := map_lift_eq_inr_append hX.symm
    have : s ∈ pomsetFp (P.induced S) (E.map Sum.inr ++ Λ') := f
    rw [env_left] at this
    obtain ⟨e, he, t, ht, ok, rfl⟩ := this
    exact ⟨e, he, t, fpr_iff.2 ⟨Λ', hΛ'.symm, ht⟩, ok, rfl⟩
  · rintro ⟨e, he, t, ht, ok, rfl⟩
    obtain ⟨Λ', rfl, f⟩ := fpr_iff.1 ht
    refine ⟨E.map Sum.inr ++ Λ', by rw [List.map_append, map_inr_lift], ?_⟩
    have : e.seq t ∈ pomsetFp (P.induced S) (E.map Sum.inr ++ Λ') := by
      rw [env_left]; exact ⟨e, he, t, f, ok, rfl⟩
    exact this

theorem fpr_env_right {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} (E : List (Loc × Val))
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FPR P S (Λ ++ E.map Sum.inr) s ↔ s ∈ seqFp {t | FPR P S Λ t} (envFp E) := by
  rw [fpr_iff]
  constructor
  · rintro ⟨X, hX, f⟩
    obtain ⟨Λ', rfl, hΛ'⟩ := map_lift_eq_append_inr hX.symm
    have : s ∈ pomsetFp (P.induced S) (Λ' ++ E.map Sum.inr) := f
    rw [env_right] at this
    obtain ⟨t, ht, e, he, ok, rfl⟩ := this
    exact ⟨t, fpr_iff.2 ⟨Λ', hΛ'.symm, ht⟩, e, he, ok, rfl⟩
  · rintro ⟨t, ht, e, he, ok, rfl⟩
    obtain ⟨Λ', rfl, f⟩ := fpr_iff.1 ht
    refine ⟨Λ' ++ E.map Sum.inr, by rw [List.map_append, map_inr_lift], ?_⟩
    have : t.seq e ∈ pomsetFp (P.induced S) (Λ' ++ E.map Sum.inr) := by
      rw [env_right]; exact ⟨t, f, e, he, ok, rfl⟩
    exact this

theorem fpr_congr {P : Pomset.{u} (Act Loc Val)} {S S' : P.E → Prop} (hS : ∀ a, S a ↔ S' a)
    {Λ : List (Slot P)} {s : Footstep Loc Val} (h : FPR P S Λ s) : FPR P S' Λ s := by
  have : S = S' := funext fun a => propext (hS a)
  subst this; exact h

/-- The cut lemma behind Prop. 3.6. -/
theorem fpr_cut {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) :
    ∀ (T : P.E → Prop), (∀ a, T a → S a) → (∀ a b, T a → S b → ¬ T b → P.lt a b) →
      (∃ a, T a) → (∃ b, S b ∧ ¬ T b) → ∀ Λ₁ Λ₂ : List (Slot P), Λ = Λ₁ ++ Λ₂ →
      (∀ a, .inl a ∈ Λ₁ → T a) → (∀ a, .inl a ∈ Λ₂ → ¬ T a) →
      ∃ t₁ t₂, FPR P T Λ₁ t₁ ∧ FPR P (fun a => S a ∧ ¬ T a) Λ₂ t₂ ∧ SeqOk t₁ t₂ ∧
        s = t₁.seq t₂ := by
  induction h with
  | act S e hS he L₁ L₂ s hs =>
    intro T hTS _ ⟨a, ha⟩ ⟨b, hb, hTb⟩
    exact (hTb (by rw [he b hb, ← he a (hTS a ha)]; exact ha)).elim
  | par S T' hT'S hsplit Λ hΛ t₁ t₂ h₁ h₂ =>
    intro T hTS hcut ⟨a, ha⟩ ⟨b, hb, hTb⟩
    obtain ⟨c, hc⟩ := fpr_nonempty h₁
    obtain ⟨d, hd, hT'd⟩ := fpr_nonempty h₂
    exfalso
    by_cases hTc : T c <;> by_cases hTd : T d
    · by_cases hT'b : T' b
      · exact (hsplit b d hT'b hd hT'd).2 (hcut d b hTd hb hTb)
      · exact (hsplit c b hc hb hT'b).1 (hcut c b hTc hb hTb)
    · exact (hsplit c d hc hd hT'd).1 (hcut c d hTc hd hTd)
    · exact (hsplit c d hc hd hT'd).2 (hcut d c hTd (hT'S c hc) hTc)
    · by_cases hT'a : T' a
      · exact (hsplit a d hT'a hd hT'd).1 (hcut a d ha hd hTd)
      · exact (hsplit c a hc (hTS a ha) hT'a).2 (hcut a c ha (hT'S c hc) hTc)
  | seq S T' hT'S hcut' Λ₁' Λ₂' t₁ t₂ h₁ h₂ ok ih₁ ih₂ =>
    intro T hTS hcut ⟨a, ha⟩ ⟨b, hb, hTb⟩ Λ₁ Λ₂ hΛ hΛ₁ hΛ₂
    have sub₁ := fpr_sub h₁
    have sub₂ := fpr_sub h₂
    have comp : (∀ x, T x → T' x) ∨ ∀ x, T' x → T x := by
      by_contra hc
      simp only [not_or, not_forall] at hc
      obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy', hy⟩⟩ := hc
      exact P.lt_irrefl x (P.lt_trans (hcut x y hx (hT'S y hy') hy)
        (hcut' y x hy' (hTS x hx) hx'))
    by_cases strict₁ : ∃ x, T' x ∧ ¬ T x
    · -- `T ⊊ T'`: split `t₁` along `T`.
      have hTT' : ∀ x, T x → T' x := by
        rcases comp with h | h
        · exact h
        · obtain ⟨x, hx, hnx⟩ := strict₁; exact absurd (h x hx) hnx
      obtain ⟨x, hx, hnx⟩ := strict₁
      have hx₁ : .inl x ∈ Λ₁' := fpr_mem h₁ x hx
      rcases List.append_eq_append_iff.1 hΛ.symm with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · obtain ⟨u₁, u₂, f₁, f₂, oku, rfl⟩ := ih₁ T hTT'
          (fun y z hy hz hnz => hcut y z hy (hT'S z hz) hnz) ⟨a, ha⟩ ⟨x, hx, hnx⟩ Λ₁ c rfl
          hΛ₁ (fun y hy => hΛ₂ y (List.mem_append_left _ hy))
        obtain ⟨ok₂, ok'⟩ := (seqOk_assoc u₁ u₂ t₂).1 ⟨oku, ok⟩
        refine ⟨u₁, u₂.seq t₂, f₁, ?_, ok', seq_assoc u₁ u₂ t₂⟩
        have g₂ : FPR P (fun y => (S y ∧ ¬ T y) ∧ ¬ (T' y ∧ ¬ T y)) Λ₂' t₂ :=
          fpr_congr (fun y => ⟨fun ⟨hy, hny⟩ => ⟨⟨hy, fun h => hny (hTT' y h)⟩,
            fun h => hny h.1⟩, fun ⟨⟨hy, _⟩, hn⟩ => ⟨hy, fun h => hn ⟨h, ‹¬ T y›⟩⟩⟩) h₂
        exact FPR.seq (fun y => S y ∧ ¬ T y) (fun y => T' y ∧ ¬ T y)
          (fun y hy => ⟨hT'S y hy.1, hy.2⟩)
          (fun y z hy hz hnz => hcut' y z hy.1 hz.1 fun h => hnz ⟨h, hz.2⟩) c Λ₂' u₂ t₂ f₂ g₂ ok₂
      · -- `Λ₁ = Λ₁' ++ c` puts `x` in `Λ₁`.
        exact absurd (hΛ₁ x (List.mem_append_left _ hx₁)) hnx
    · have hT'T : ∀ x, T' x → T x := fun x hx => by
        by_contra hnx; exact strict₁ ⟨x, hx, hnx⟩
      by_cases strict₂ : ∃ x, T x ∧ ¬ T' x
      · -- `T' ⊊ T`: split `t₂` along `T ∧ ¬T'`.
        obtain ⟨x, hx, hnx⟩ := strict₂
        have hx₂ : .inl x ∈ Λ₂' := fpr_mem h₂ x ⟨hTS x hx, hnx⟩
        rcases List.append_eq_append_iff.1 hΛ.symm with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · exact absurd (hΛ₂ x (List.mem_append_right _ hx₂)) (not_not.2 hx)
        · obtain ⟨v₁, v₂, f₁, f₂, okv, rfl⟩ := ih₂ (fun y => T y ∧ ¬ T' y)
            (fun y hy => ⟨hTS y hy.1, hy.2⟩)
            (fun y z hy hz hnz => hcut y z hy.1 hz.1 fun h => hnz ⟨h, hz.2⟩)
            ⟨x, hx, hnx⟩ ⟨b, ⟨hb, fun h => hTb (hT'T b h)⟩, fun h => hTb h.1⟩ c Λ₂ rfl
            (fun y hy => ⟨hΛ₁ y (List.mem_append_right _ hy), (sub₂ y (List.mem_append_left _ hy)).2⟩)
            (fun y hy h => hΛ₂ y hy h.1)
          obtain ⟨ok₁, ok'⟩ := (seqOk_assoc t₁ v₁ v₂).2 ⟨okv, ok⟩
          refine ⟨t₁.seq v₁, v₂, FPR.seq T T' hT'T
            (fun y z hy hz hnz => hcut' y z hy (hTS z hz) hnz) Λ₁' c t₁ v₁ h₁ f₁ ok₁, ?_, ok',
            (seq_assoc t₁ v₁ v₂).symm⟩
          · exact fpr_congr (fun y => ⟨fun ⟨⟨hy, _⟩, hn⟩ => ⟨hy, fun h => hn ⟨h, ‹¬ T' y›⟩⟩,
              fun ⟨hy, hny⟩ => ⟨⟨hy, fun h => hny (hT'T y h)⟩, fun h => hny h.1⟩⟩) f₂
      · -- `T = T'` on the events: move the foreign writes between the halves.
        have hTT' : ∀ x, T x → T' x := fun x hx => by
          by_contra hnx; exact strict₂ ⟨x, hx, hnx⟩
        have heq : T' = T := funext fun x => propext ⟨hT'T x, hTT' x⟩
        subst heq
        rcases List.append_eq_append_iff.1 hΛ.symm with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · obtain ⟨E, rfl⟩ := eq_map_inr_of_no_inl c fun y hy =>
            hΛ₂ y (List.mem_append_left _ hy) (sub₁ y (List.mem_append_right _ hy))
          obtain ⟨t₁', ht₁', e, he, oke, rfl⟩ := (fpr_env_right E Λ₁ t₁).1 h₁
          obtain ⟨ok₂, ok'⟩ := (seqOk_assoc t₁' e t₂).1 ⟨oke, ok⟩
          exact ⟨t₁', e.seq t₂, ht₁', (fpr_env_left E Λ₂' _).2 ⟨e, he, t₂, h₂, ok₂, rfl⟩, ok',
            seq_assoc t₁' e t₂⟩
        · obtain ⟨E, rfl⟩ := eq_map_inr_of_no_inl c fun y hy =>
            (sub₂ y (List.mem_append_left _ hy)).2 (hΛ₁ y (List.mem_append_right _ hy))
          obtain ⟨e, he, t₂', ht₂', oke, rfl⟩ := (fpr_env_left E Λ₂ t₂).1 h₂
          obtain ⟨ok₁, ok'⟩ := (seqOk_assoc t₁ e t₂').2 ⟨oke, ok⟩
          exact ⟨t₁.seq e, t₂', (fpr_env_right E Λ₁' _).2 ⟨t₁, h₁, e, he, ok₁, rfl⟩, ht₂', ok',
            (seq_assoc t₁ e t₂').symm⟩

/-- `P ≅ P↾⊤`. -/
def topIso (P : Pomset.{u} (Act Loc Val)) : Iso P (P.induced fun _ => True) where
  toEquiv := (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

theorem fp_iff_fpr_top {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP P Λ s ↔ FPR P (fun _ => True) Λ s := by
  have hmap : (Λ.map (Slot.map (topIso P))).map (Slot.lift fun _ => True) = Λ := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Λ]
    refine List.map_congr_left fun x _ => ?_
    rcases x with a | w <;> rfl
  rw [← fp_iso_iff (topIso P) Λ s, fp_iff_fpr, hmap]

/-- Prop. 3.6, the core case: a proper cut `D` of `P` and `Λ = Λ₁;Λ₂` along it give
`⟦P⟧_Λ = ⟦P↾D⟧_{Λ₁} ◁ ⟦P↾¬D⟧_{Λ₂}`. -/
theorem cut_eq (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop) (hD : IsCut P D)
    (hp : Proper P D) (Λ₁ : List (Slot (P.induced D)))
    (Λ₂ : List (Slot (P.induced fun e => ¬ D e))) :
    pomsetFp P (Λ₁.map (Slot.lift D) ++ Λ₂.map (Slot.lift _)) =
      seqFp (pomsetFp (P.induced D) Λ₁) (pomsetFp (P.induced fun e => ¬ D e) Λ₂) := by
  ext s
  constructor
  · intro h
    have h' := (fp_iff_fpr_top _ s).1 h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
    obtain ⟨t₁, t₂, f₁, f₂, ok, rfl⟩ := fpr_cut h' D (fun _ _ => trivial)
      (fun x y hx _ hy => hD x y hx hy) ⟨a, ha⟩ ⟨b, trivial, hb⟩ _ _ rfl
      (fun x hx => by
        obtain ⟨y, -, hy⟩ := List.mem_map.1 hx
        rcases y with ⟨y, hy'⟩ | w
        · cases hy; exact hy'
        · cases hy)
      (fun x hx => by
        obtain ⟨y, -, hy⟩ := List.mem_map.1 hx
        rcases y with ⟨y, hy'⟩ | w
        · cases hy; exact hy'
        · cases hy)
    refine ⟨t₁, (fp_iff_fpr D Λ₁ t₁).2 f₁, t₂, (fp_iff_fpr _ Λ₂ t₂).2 ?_, ok, rfl⟩
    exact fpr_congr (fun y => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩) f₂
  · rintro ⟨t₁, h₁, t₂, h₂, ok, rfl⟩
    exact FP.seq P D hD Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok

/-- Prop. 3.6 for `P₁ · P₂` with nonempty operands:
`⟦P₁ · P₂⟧_{Λ₁;Λ₂} = ⟦P₁⟧_{Λ₁} ◁ ⟦P₂⟧_{Λ₂}`. -/
theorem concat_eq (P₁ P₂ : Pomset.{u} (Act Loc Val)) [Nonempty P₁.E] [Nonempty P₂.E]
    (Λ₁ : List (Slot P₁)) (Λ₂ : List (Slot P₂)) :
    pomsetFp (concat P₁ P₂) (Λ₁.map (Slot.inLeft (Q := P₂)) ++ Λ₂.map (Slot.inRight (Q := P₁))) =
      seqFp (pomsetFp P₁ Λ₁) (pomsetFp P₂ Λ₂) := by
  let D : (concat P₁ P₂).E → Prop := fun s => s.isLeft = true
  have hp : Proper (concat P₁ P₂) D :=
    ⟨⟨.inl (Classical.arbitrary _), rfl⟩, ⟨.inr (Classical.arbitrary _), Bool.false_ne_true⟩⟩
  have h₁ : (Λ₁.map (Slot.map (concatLeft P₁ P₂).symm)).map (Slot.lift D) =
      Λ₁.map (Slot.inLeft (Q := P₂)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with a | w
    · exact congrArg Sum.inl (concatLeft_symm_apply P₁ P₂ a)
    · rfl
  have h₂ : (Λ₂.map (Slot.map (concatRight P₁ P₂).symm)).map (Slot.lift fun s => ¬ D s) =
      Λ₂.map (Slot.inRight (Q := P₁)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with b | w
    · exact congrArg Sum.inl (concatRight_symm_apply P₁ P₂ b)
    · rfl
  have := cut_eq (concat P₁ P₂) D (isCut_concat P₁ P₂) hp
    (Λ₁.map (Slot.map (concatLeft P₁ P₂).symm)) (Λ₂.map (Slot.map (concatRight P₁ P₂).symm))
  rw [h₁, h₂] at this
  rw [this]
  congr 1
  · ext s; exact fp_iso_iff _ Λ₁ s
  · ext s; exact fp_iso_iff _ Λ₂ s

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
