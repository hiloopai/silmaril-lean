module

public import Silmaril.SSA.Krishnaswami.Seg.BaseImg.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseImg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe e e' u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {E' : Type e'} {X : Type*} {Y : Type*} {Y' : Type*} {Z : Type*} {Z' : Type*}

variable {lab : E → Z → Prop} {lab' : E' → Z' → Prop} {F : Z → Obs E (Y ⊕ Z)}
  {G : Z' → Obs E' (Y' ⊕ Z')} {t : Z → Z'} {v : Y → Y'} {u : E → E'}

theorem proof_img_round (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z} {w : Z'} :
    (m, Sum.inr w) ∈ (G (t z)).ex ↔ ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (F z).ex := by
  rw [hG z]
  constructor
  · rintro ⟨e, he, h2⟩
    rcases e with y | z'
    · exact absurd h2 (by simp)
    · exact ⟨z', (Sum.inr.inj h2).symm, he⟩
  · rintro ⟨z', rfl, he⟩
    exact ⟨Sum.inr z', he, rfl⟩

theorem proof_img_exit (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z} {y' : Y'} :
    (m, Sum.inl y') ∈ (G (t z)).ex ↔ ∃ y, v y = y' ∧ (m, Sum.inl y) ∈ (F z).ex := by
  rw [hG z]
  constructor
  · rintro ⟨e, he, h2⟩
    rcases e with y | z'
    · exact ⟨y, Sum.inl.inj h2, he⟩
    · exact absurd h2 (by simp)
  · rintro ⟨y, rfl, he⟩
    exact ⟨Sum.inl y, he, rfl⟩

theorem proof_img_reach_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z z' : Z}
    (hr : Reach F m z z') : Reach G m (t z) (t z') := by
  induction hr with
  | refl => exact Reach.refl _
  | head hr _ ih => exact Reach.head ((proof_img_round hG).2 ⟨_, rfl, hr⟩) ih

theorem proof_img_reach_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z}
    {w : Z'} (hr : Reach G m (t z) w) : ∃ z', w = t z' ∧ Reach F m z z' := by
  generalize hx : t z = x at hr
  induction hr generalizing z with
  | refl => exact ⟨z, hx.symm, Reach.refl z⟩
  | head hr _ ih =>
    subst hx
    obtain ⟨z₁, rfl, hr₁⟩ := (proof_img_round hG).1 hr
    obtain ⟨z', e, hr'⟩ := ih rfl
    exact ⟨z', e, Reach.head hr₁ hr'⟩

theorem proof_img_silAt_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hl : ∀ d z, lab d z → lab' (u d) (t z)) {d : E} {z : Z} (hs : SilAt lab F d z) :
    SilAt lab' G (u d) (t z) := by
  refine ⟨fun w => ∃ z, w = t z ∧ SilAt lab F d z, ⟨z, rfl, hs⟩, ?_⟩
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨hl', m, z', hr, hm, hz'⟩ := hz.unfold
  exact ⟨hl d z hl', m, t z', (proof_img_round hG).2 ⟨z', rfl, hr⟩, hm, z', rfl, hz'⟩

theorem proof_img_silAt_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hkept : ∀ z m z', (m, Sum.inr z') ∈ (F z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    {d : E} {d' : E'} {z : Z} (hd : lab d z) (hs : SilAt lab' G d' (t z)) : SilAt lab F d z := by
  refine ⟨fun z => lab d z ∧ SilAt lab' G d' (t z), ⟨hd, hs⟩, ?_⟩
  rintro z ⟨hz, hs⟩
  obtain ⟨-, m, w, hr, hm, hw⟩ := hs.unfold
  obtain ⟨z', rfl, hr'⟩ := (proof_img_round hG).1 hr
  exact ⟨hz, m, z', hr', hm, hkept z m z' hr' hm d hz, hw⟩

theorem proof_img_infM_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {z : Z} (hs : InfM F z) :
    InfM G (t z) := by
  refine ⟨fun w => ∃ z, w = t z ∧ InfM F z, ⟨z, rfl, hs⟩, ?_⟩
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨m, z', hr, hm, hz'⟩ := hz.unfold
  exact ⟨m, t z', proof_img_reach_map hG hr, hm, z', rfl, hz'⟩

theorem proof_img_infM_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {z : Z}
    (hs : InfM G (t z)) : InfM F z := by
  refine ⟨fun z => InfM G (t z), hs, ?_⟩
  intro z hz
  obtain ⟨m, w, hr, hm, hw⟩ := hz.unfold
  obtain ⟨z', rfl, hr'⟩ := proof_img_reach_comap hG hr
  exact ⟨m, z', hr', hm, hw⟩

theorem proof_dagger_img (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hl : ∀ d z, lab d z → lab' (u d) (t z))
    (hl' : ∀ d' z, lab' d' (t z) → ∃ d, u d = d' ∧ lab d z)
    (hkept : ∀ z m z', (m, Sum.inr z') ∈ (F z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    (z : Z) : dagger lab' G (t z) = img v u (dagger lab F z) := by
  refine ext' (fun m y' => ?_) (fun d' => ?_) ?_
  · constructor
    · rintro ⟨a, w, b, hr, he, rfl⟩
      obtain ⟨z₁, rfl, hr'⟩ := proof_img_reach_comap hG hr
      obtain ⟨y, rfl, he'⟩ := (proof_img_exit hG).1 he
      exact ⟨y, ⟨a, z₁, b, hr', he', rfl⟩, rfl⟩
    · rintro ⟨y, ⟨a, z₁, b, hr, he, e⟩, rfl⟩
      exact ⟨a, t z₁, b, proof_img_reach_map hG hr, (proof_img_exit hG).2 ⟨y, rfl, he⟩, e⟩
  · constructor
    · rintro ⟨a, w, hr, hd | hs⟩
      · obtain ⟨z₁, rfl, hr'⟩ := proof_img_reach_comap hG hr
        rw [hG z₁] at hd
        obtain ⟨d₀, hd₀, rfl⟩ := hd
        exact ⟨d₀, ⟨a, z₁, hr', Or.inl hd₀⟩, rfl⟩
      · obtain ⟨z₁, rfl, hr'⟩ := proof_img_reach_comap hG hr
        obtain ⟨d, rfl, hld⟩ := hl' d' z₁ hs.unfold.1
        exact ⟨d, ⟨a, z₁, hr', Or.inr (proof_img_silAt_comap hG hkept hld hs)⟩, rfl⟩
    · rintro ⟨d, ⟨a, z₁, hr, hd | hs⟩, rfl⟩
      · refine ⟨a, t z₁, proof_img_reach_map hG hr, Or.inl ?_⟩
        rw [hG z₁]
        exact ⟨d, hd, rfl⟩
      · exact ⟨a, t z₁, proof_img_reach_map hG hr, Or.inr (proof_img_silAt_map hG hl hs)⟩
  · constructor
    · rintro (⟨a, w, hr, hi⟩ | hi)
      · obtain ⟨z₁, rfl, hr'⟩ := proof_img_reach_comap hG hr
        rw [hG z₁] at hi
        exact Or.inl ⟨a, z₁, hr', hi⟩
      · exact Or.inr (proof_img_infM_comap hG hi)
    · rintro (⟨a, z₁, hr, hi⟩ | hi)
      · refine Or.inl ⟨a, t z₁, proof_img_reach_map hG hr, ?_⟩
        rw [hG z₁]
        exact hi
      · exact Or.inr (proof_img_infM_map hG hi)

end Obs

end SSA.Seg
