module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Iso
public import Silmaril.Semantics.Pomset.Split.Thms

/-!
# Proofs: footprints of sub-pomsets inside an ambient pomset

`FP (P↾S) Λ' s ↔ FPR P S (Λ'.map (Slot.lift S)) s`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u u' v w

variable {Loc : Type v} {Val : Type w}

theorem lift_injective {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) :
    Function.Injective (Slot.lift D) := by
  rintro (a | w) (b | w') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · change (Sum.inr w : Slot P) = Sum.inr w' at h
    exact congrArg Sum.inr (Sum.inr.inj h)

theorem restrict_map {P : Pomset.{u} (Act Loc Val)} (S : P.E → Prop) {Λ : List (Slot P)}
    (h : ∀ a, .inl a ∈ Λ → S a) : (Λ.filterMap (Slot.restrict S)).map (Slot.lift S) = Λ := by
  induction Λ with
  | nil => rfl
  | cons x Λ ih =>
    have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases x with a | w
    · have ha : S a := h a (by simp)
      simp only [List.filterMap_cons, Slot.restrict, ha, dite_true, List.map_cons]
      rw [ih]; rfl
    · simp only [List.filterMap_cons, Slot.restrict, List.map_cons]
      rw [ih]; rfl

theorem symm_mk {Q : Pomset.{u} (Act Loc Val)} {P : Pomset.{u'} (Act Loc Val)}
    {S : P.E → Prop} (e : Iso Q (P.induced S)) (q : Q.E) (h : S (e.toEquiv q).1) :
    e.toEquiv.symm ⟨(e.toEquiv q).1, h⟩ = q :=
  e.toEquiv.symm_apply_apply q

theorem apply_mk {Q : Pomset.{u} (Act Loc Val)} {P : Pomset.{u'} (Act Loc Val)}
    {S : P.E → Prop} (e : Iso Q (P.induced S)) (p : P.E) (hp : S p) :
    (e.toEquiv (e.toEquiv.symm ⟨p, hp⟩)).1 = p :=
  congrArg Subtype.val (e.toEquiv.apply_symm_apply (⟨p, hp⟩ : (P.induced S).E))

theorem lt_mk {Q : Pomset.{u} (Act Loc Val)} {P : Pomset.{u'} (Act Loc Val)}
    {S : P.E → Prop} (e : Iso Q (P.induced S)) (a b : P.E) (ha : S a) (hb : S b) :
    Q.lt (e.toEquiv.symm ⟨a, ha⟩) (e.toEquiv.symm ⟨b, hb⟩) ↔ P.lt a b := by
  rw [← e.lt_iff]
  change P.lt (e.toEquiv (e.toEquiv.symm ⟨a, ha⟩)).1 (e.toEquiv (e.toEquiv.symm ⟨b, hb⟩)).1 ↔ _
  rw [apply_mk, apply_mk]

variable [DecidableEq Loc]

theorem fp_to_fpr {Q : Pomset.{u} (Act Loc Val)} {Λ : List (Slot Q)} {s : Footstep Loc Val}
    (h : FP Q Λ s) : ∀ {P : Pomset.{u'} (Act Loc Val)} {S : P.E → Prop}
      (e : Iso Q (P.induced S)), FPR P S ((Λ.map (Slot.map e)).map (Slot.lift S)) s := by
  induction h with
  | act Q a ha L₁ L₂ s hs =>
    intro P S e
    have hu : ∀ p, S p → p = (e.toEquiv a).1 := fun p hp => by
      have h1 := ha (e.toEquiv.symm ⟨p, hp⟩)
      calc p = (e.toEquiv (e.toEquiv.symm ⟨p, hp⟩)).1 := (apply_mk e p hp).symm
        _ = (e.toEquiv a).1 := by rw [h1]
    have hl : P.label (e.toEquiv a).1 = Q.label a := e.label_eq a
    have := FPR.act S (e.toEquiv a).1 (e.toEquiv a).2 hu L₁ L₂ s (by rw [hl]; exact hs)
    convert this using 1
    simp only [List.map_append, List.map_map, List.map_cons]
    congr 1
  | seq Q D hD Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok ih₁ ih₂ =>
    intro P S e
    let T : P.E → Prop := fun p => ∃ h : S p, D (e.toEquiv.symm ⟨p, h⟩)
    have hTS : ∀ p, T p → S p := fun p h => h.1
    have hTD : ∀ q, T (e.toEquiv q).1 ↔ D q := fun q =>
      ⟨fun ⟨_, h⟩ => by rwa [symm_mk] at h, fun h => ⟨(e.toEquiv q).2, by rwa [symm_mk]⟩⟩
    have hT'S : ∀ p, (S p ∧ ¬ T p) → S p := fun p h => h.1
    have hT'D : ∀ q, (S (e.toEquiv q).1 ∧ ¬ T (e.toEquiv q).1) ↔ ¬ D q := fun q => by
      rw [hTD]; exact ⟨fun h => h.2, fun h => ⟨(e.toEquiv q).2, h⟩⟩
    have hcut : ∀ a b, T a → S b → ¬ T b → P.lt a b := by
      rintro a b ⟨ha, hDa⟩ hb hTb
      have hDb : ¬ D (e.toEquiv.symm ⟨b, hb⟩) := fun h => hTb ⟨hb, h⟩
      exact (lt_mk e a b ha hb).1 (hD _ _ hDa hDb)
    have := FPR.seq S T hTS hcut _ _ t₁ t₂ (ih₁ (e.inducedSub hTS hTD))
      (ih₂ (e.inducedSub hT'S hT'D)) ok
    convert this using 1
    simp only [List.map_append, List.map_map]
    congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> rcases x with a | w <;> rfl
  | par Q D hD Λ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro P S e
    let T : P.E → Prop := fun p => ∃ h : S p, D (e.toEquiv.symm ⟨p, h⟩)
    have hTS : ∀ p, T p → S p := fun p h => h.1
    have hTD : ∀ q, T (e.toEquiv q).1 ↔ D q := fun q =>
      ⟨fun ⟨_, h⟩ => by rwa [symm_mk] at h, fun h => ⟨(e.toEquiv q).2, by rwa [symm_mk]⟩⟩
    have hT'S : ∀ p, (S p ∧ ¬ T p) → S p := fun p h => h.1
    have hT'D : ∀ q, (S (e.toEquiv q).1 ∧ ¬ T (e.toEquiv q).1) ↔ ¬ D q := fun q => by
      rw [hTD]; exact ⟨fun h => h.2, fun h => ⟨(e.toEquiv q).2, h⟩⟩
    have hsplit : ∀ a b, T a → S b → ¬ T b → ¬ P.lt a b ∧ ¬ P.lt b a := by
      rintro a b ⟨ha, hDa⟩ hb hTb
      have hDb : ¬ D (e.toEquiv.symm ⟨b, hb⟩) := fun h => hTb ⟨hb, h⟩
      obtain ⟨h₁, h₂⟩ := hD _ _ hDa hDb
      exact ⟨fun h => h₁ ((lt_mk e a b ha hb).2 h), fun h => h₂ ((lt_mk e b a hb ha).2 h)⟩
    have proj : ∀ (D₀ : Q.E → Prop) (T₀ : P.E → Prop) (h₀S : ∀ p, T₀ p → S p)
        (h₀ : ∀ q, T₀ (e.toEquiv q).1 ↔ D₀ q),
        ((Λ.filterMap (Slot.parProj D₀)).map (Slot.map (e.inducedSub h₀S h₀))).map
            (Slot.lift T₀) =
          ((Λ.map (Slot.map e)).map (Slot.lift S)).filterMap (Slot.relProj T₀) := by
      intro D₀ T₀ h₀S h₀
      rw [List.map_map, List.map_filterMap, List.map_map, List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      rcases x with q | w
      · by_cases hq : D₀ q
        · have hT : T₀ (e.toEquiv q).1 := (h₀ q).2 hq
          simp only [Function.comp_apply, Slot.parProj, hq, dite_true, Option.map_some,
            Slot.map, Sum.map_inl, Slot.lift, Slot.relProj, hT, ite_true]
          rfl
        · have hT : ¬ T₀ (e.toEquiv q).1 := fun h => hq ((h₀ q).1 h)
          simp only [Function.comp_apply, Slot.parProj, hq, dite_false, Slot.map, Sum.map_inl,
            Slot.lift, Slot.relProj, hT, ite_false]
          rw [show P.label (e.toEquiv q).1 = Q.label q from e.label_eq q]
          split <;> rfl
      · rfl
    have hΛ : ∀ a, .inl a ∈ (Λ.map (Slot.map e)).map (Slot.lift S) → S a := by
      intro a ha
      rw [List.map_map] at ha
      obtain ⟨x, -, hx⟩ := List.mem_map.1 ha
      rcases x with q | w
      · have hx' : Sum.inl (e.toEquiv q).1 = (Sum.inl a : Slot P) := hx
        cases hx'
        exact (e.toEquiv q).2
      · cases hx
    exact FPR.par S T hTS hsplit _ hΛ t₁ t₂
      (by rw [← proj D T hTS hTD]; exact ih₁ _)
      (by rw [← proj _ _ hT'S hT'D]; exact ih₂ _) z₁ z₁' z₂ z₂' c c'

theorem fpr_sub {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) : ∀ a, .inl a ∈ Λ → S a := by
  induction h with
  | act S e hS _ L₁ L₂ =>
    intro a ha
    simp only [List.mem_append, List.mem_map, List.mem_cons, reduceCtorEq, and_false,
      exists_false, false_or, or_false, Sum.inl.injEq] at ha
    rw [ha]; exact hS
  | seq S T hT _ Λ₁ Λ₂ _ _ _ _ _ ih₁ ih₂ =>
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hT a (ih₁ a h)
    · exact (ih₂ a h).1
  | par S T _ _ Λ hΛ => exact hΛ

theorem fpr_to_fp {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FPR P S Λ s) :
    ∃ Λ' : List (Slot (P.induced S)), Λ = Λ'.map (Slot.lift S) ∧ FP (P.induced S) Λ' s := by
  induction h with
  | act S e hS he L₁ L₂ s hs =>
    refine ⟨L₁.map .inr ++ .inl (⟨e, hS⟩ : (P.induced S).E) :: L₂.map .inr, ?_,
      FP.act (P.induced S) (⟨e, hS⟩ : (P.induced S).E)
        (fun a => Subtype.ext (he a.1 a.2)) L₁ L₂ s hs⟩
    simp only [List.map_append, List.map_map, List.map_cons]
    rfl
  | seq S T hTS hcut Λ₁ Λ₂ t₁ t₂ _ _ ok ih₁ ih₂ =>
    obtain ⟨N₁, rfl, f₁⟩ := ih₁
    obtain ⟨N₂, rfl, f₂⟩ := ih₂
    let D : (P.induced S).E → Prop := fun q => T q.1
    let i₁ : Iso (P.induced T) ((P.induced S).induced D) :=
      inducedNested hTS fun _ _ => Iff.rfl
    let i₂ : Iso (P.induced fun a => S a ∧ ¬ T a) ((P.induced S).induced fun q => ¬ D q) :=
      inducedNested (fun _ h => h.1) fun _ hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    refine ⟨(N₁.map (Slot.map i₁)).map (Slot.lift D) ++
      (N₂.map (Slot.map i₂)).map (Slot.lift fun q => ¬ D q), ?_,
      FP.seq (P.induced S) D (fun a b ha hb => hcut a.1 b.1 ha b.2 hb) _ _ t₁ t₂
        ((fp_iso_iff i₁ N₁ t₁).2 f₁) ((fp_iso_iff i₂ N₂ t₂).2 f₂) ok⟩
    simp only [List.map_append, List.map_map]
    congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> rcases x with a | w <;> rfl
  | par S T hTS hsplit Λ hΛ t₁ t₂ _ _ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    obtain ⟨N₁, h₁, f₁⟩ := ih₁
    obtain ⟨N₂, h₂, f₂⟩ := ih₂
    let Λ' := Λ.filterMap (Slot.restrict S)
    have hΛ' : Λ'.map (Slot.lift S) = Λ := restrict_map S hΛ
    let D : (P.induced S).E → Prop := fun q => T q.1
    let i₁ : Iso (P.induced T) ((P.induced S).induced D) :=
      inducedNested hTS fun _ _ => Iff.rfl
    let i₂ : Iso (P.induced fun a => S a ∧ ¬ T a) ((P.induced S).induced fun q => ¬ D q) :=
      inducedNested (fun _ h => h.1) fun _ hp => ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    have key : ∀ (D₀ : (P.induced S).E → Prop) (T₀ : P.E → Prop)
        (hD₀ : ∀ a (ha : S a), D₀ ⟨a, ha⟩ ↔ T₀ a) (N : List (Slot (P.induced T₀)))
        (i : Iso (P.induced T₀) ((P.induced S).induced D₀))
        (hi : ∀ a, ((i.toEquiv a).1).1 = a.1)
        (hN : Λ.filterMap (Slot.relProj T₀) = N.map (Slot.lift T₀)),
        Λ'.filterMap (Slot.parProj D₀) = N.map (Slot.map i) := by
      intro D₀ T₀ hD₀ N i hi hN
      apply List.map_injective_iff.2 (lift_injective D₀)
      apply List.map_injective_iff.2 (lift_injective S)
      simp only [List.map_map]
      have : (N.map (Slot.lift S ∘ Slot.lift D₀ ∘ Slot.map i)) = N.map (Slot.lift T₀) := by
        refine List.map_congr_left fun x _ => ?_
        rcases x with a | w
        · exact congrArg Sum.inl (hi a)
        · rfl
      rw [this, ← hN, ← hΛ', List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun y _ => ?_
      rcases y with ⟨a, ha⟩ | w
      · by_cases hT : T₀ a
        · have hD : D₀ ⟨a, ha⟩ := (hD₀ a ha).2 hT
          simp only [Function.comp_apply, Slot.parProj, hD, dite_true, Option.map_some,
            Slot.lift, Slot.relProj, hT, ite_true]
        · have hD : ¬ D₀ ⟨a, ha⟩ := fun h => hT ((hD₀ a ha).1 h)
          simp only [Function.comp_apply, Slot.parProj, hD, dite_false, Slot.lift,
            Slot.relProj, hT, ite_false]
          have hl' : (P.induced S).label ⟨a, ha⟩ = P.label a := rfl
          rw [hl']
          cases P.label a <;> rfl
      · rfl
    have e₁ := key D T (fun _ _ => Iff.rfl) N₁ i₁ (fun _ => rfl) h₁
    have e₂ := key (fun q => ¬ D q) (fun a => S a ∧ ¬ T a)
      (fun _ ha => ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩) N₂ i₂ (fun _ => rfl) h₂
    refine ⟨Λ', hΛ'.symm, ?_⟩
    exact FP.par (P.induced S) D (fun a b ha hb => hsplit a.1 b.1 ha b.2 hb) Λ' t₁ t₂
      (by rw [e₁]; exact (fp_iso_iff i₁ N₁ t₁).2 f₁)
      (by rw [e₂]; exact (fp_iso_iff i₂ N₂ t₂).2 f₂) z₁ z₁' z₂ z₂' c c'

theorem fp_iff_fpr {P : Pomset.{u} (Act Loc Val)} (S : P.E → Prop)
    (Λ : List (Slot (P.induced S))) (s : Footstep Loc Val) :
    FP (P.induced S) Λ s ↔ FPR P S (Λ.map (Slot.lift S)) s := by
  constructor
  · intro h
    have := fp_to_fpr h (Iso.refl (P.induced S))
    convert this using 1
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with a | w
    · change _ = Sum.inl ((Iso.refl (P.induced S)).toEquiv a).1
      rw [Iso.refl_toEquiv]; rfl
    · rfl
  · intro h
    obtain ⟨Λ', hΛ, f⟩ := fpr_to_fp h
    rwa [(List.map_injective_iff.2 (lift_injective S)) hΛ]

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
