module

public import Silmaril.SSA.Krishnaswami.Seg.BaseCodiag.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseCodiag.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {Y : Type v} {Z : Type w}

variable {lab : E → Z → Prop} {f : Z → Obs E ((Y ⊕ Z) ⊕ Z)}

theorem proof_mergeBody_eq (z : Z) : mergeBody f z = map (Sum.elim (fun e => e) Sum.inr) (f z) := by
  rw [← bind_ret_eq_map]
  unfold mergeBody
  congr 1
  funext e
  cases e <;> rfl

theorem proof_merge_round {m : Mark} {z z' : Z} :
    (m, Sum.inr z') ∈ (mergeBody f z).ex ↔
      (m, Sum.inr z') ∈ (f z).ex ∨ (m, Sum.inl (Sum.inr z')) ∈ (f z).ex := by
  rw [proof_mergeBody_eq]
  constructor
  · rintro ⟨e, he, h2⟩
    rcases e with e | w
    · obtain rfl : e = Sum.inr z' := h2
      exact Or.inr he
    · obtain rfl := Sum.inr.inj h2
      exact Or.inl he
  · rintro (he | he)
    · exact ⟨Sum.inr z', he, rfl⟩
    · exact ⟨Sum.inl (Sum.inr z'), he, rfl⟩

theorem proof_merge_exit {m : Mark} {z : Z} {y : Y} :
    (m, Sum.inl y) ∈ (mergeBody f z).ex ↔ (m, Sum.inl (Sum.inl y)) ∈ (f z).ex := by
  rw [proof_mergeBody_eq]
  constructor
  · rintro ⟨e, he, h2⟩
    rcases e with e | w
    · obtain rfl : e = Sum.inl y := h2
      exact he
    · exact absurd h2 (by simp)
  · exact fun he => ⟨Sum.inl (Sum.inl y), he, rfl⟩

theorem proof_merge_dead (z : Z) : (mergeBody f z).dead = (f z).dead := by
  rw [proof_mergeBody_eq]
  rfl

theorem proof_merge_inf (z : Z) : (mergeBody f z).inf ↔ (f z).inf := by
  rw [proof_mergeBody_eq]
  exact Iff.rfl

theorem proof_reach_inner {m : Mark} {z z' : Z} (h : Reach f m z z') : Reach (mergeBody f) m z z' :=
  Reach.map (t := fun z => z) (fun _ _ _ he => proof_merge_round.2 (Or.inl he)) h

theorem proof_reach_outer {m : Mark} {z z' : Z} (h : Reach (dagger lab f) m z z') :
    Reach (mergeBody f) m z z' := by
  induction h with
  | refl => exact Reach.refl _
  | head hr _ ih =>
    obtain ⟨m₁, z₁, m₂, h1, he, rfl⟩ := mem_dagger_ex.1 hr
    exact ((proof_reach_inner h1).tail (proof_merge_round.2 (Or.inr he))).trans ih

theorem proof_reach_merge {m : Mark} {z z' : Z} (h : Reach (mergeBody f) m z z') :
    ∃ m₁ z₁ m₂, Reach (dagger lab f) m₁ z z₁ ∧ Reach f m₂ z₁ z' ∧ m = m₁ * m₂ := by
  induction h with
  | refl z => exact ⟨1, z, 1, Reach.refl z, Reach.refl z, by simp⟩
  | @head a b z w z' hr _ ih =>
    obtain ⟨m₁, z₁, m₂, h1, h2, rfl⟩ := ih
    rcases proof_merge_round.1 hr with hi | ho
    · cases h1 with
      | refl => exact ⟨1, z, a * m₂, Reach.refl z, Reach.head hi h2, by simp⟩
      | @head c c' _ p _ hr1 hr2 =>
        obtain ⟨x₁, q, x₂, hq, he, rfl⟩ := mem_dagger_ex.1 hr1
        exact ⟨a * x₁ * x₂ * c', z₁, m₂,
          Reach.head (mem_dagger_ex.2 ⟨a * x₁, q, x₂, Reach.head hi hq, he, rfl⟩) hr2, h2,
          by simp [mul_assoc]⟩
    · exact ⟨a * m₁, z₁, m₂,
        Reach.head (mem_dagger_ex.2 ⟨1, z, a, Reach.refl z, ho, by simp⟩) h1, h2,
        by simp [mul_assoc]⟩

theorem proof_silAt_inner {d : E} {z : Z} (h : SilAt lab f d z) : SilAt lab (mergeBody f) d z :=
  SilAt.map (t := fun z => z) (fun _ _ hl => hl) (fun _ _ _ he => proof_merge_round.2 (Or.inl he)) h

theorem proof_silAt_outer
    (hf : ∀ z m z', (m, Sum.inr z') ∈ (f z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    {d : E} {z : Z} (h : SilAt lab (dagger lab f) d z) : SilAt lab (mergeBody f) d z := by
  let I : Z → Prop := fun v => lab d v ∧ ∃ m w m' v', Reach f m v w ∧
    (m', Sum.inl (Sum.inr v')) ∈ (f w).ex ∧ m.moved = false ∧ m'.moved = false ∧
    SilAt lab (dagger lab f) d v'
  have key : ∀ v, SilAt lab (dagger lab f) d v → I v := by
    intro v hv
    obtain ⟨hl, m, v', hr, hm, hv'⟩ := hv.unfold
    obtain ⟨m₁, w, m₂, hw, he, rfl⟩ := mem_dagger_ex.1 hr
    have hm' : m₁.moved = false ∧ m₂.moved = false := by simpa using hm
    exact ⟨hl, m₁, w, m₂, v', hw, he, hm'.1, hm'.2, hv'⟩
  refine ⟨I, key z h, ?_⟩
  rintro v ⟨hl, m, w, m', v', hr, he, hm, hm', hs⟩
  refine ⟨hl, ?_⟩
  cases hr with
  | refl => exact ⟨m', v', proof_merge_round.2 (Or.inr he), hm', key v' hs⟩
  | @head a₁ a₂ _ p _ hr1 hr2 =>
    have ha : a₁.moved = false ∧ a₂.moved = false := by simpa using hm
    exact ⟨a₁, p, proof_merge_round.2 (Or.inl hr1), ha.1, hf v a₁ p hr1 ha.1 d hl, a₂, w, m', v', hr2, he,
      ha.2, hm', hs⟩

theorem proof_silAt_merge {d : E} {z : Z} (hs : SilAt lab (mergeBody f) d z) :
    SilAt lab (dagger lab f) d z ∨ ∃ m w, Reach (mergeBody f) m z w ∧ SilAt lab f d w := by
  by_cases hc : ∃ m w, Reach (mergeBody f) m z w ∧ SilAt lab f d w
  · exact Or.inr hc
  refine Or.inl ?_
  have claim : ∀ v, SilAt lab (mergeBody f) d v → ¬ SilAt lab f d v →
      ∃ m w m' v', Reach f m v w ∧ m.moved = false ∧ (m', Sum.inl (Sum.inr v')) ∈ (f w).ex ∧
        m'.moved = false ∧ SilAt lab (mergeBody f) d v' := by
    intro v hv hnf
    by_contra hno
    apply hnf
    refine ⟨fun x => SilAt lab (mergeBody f) d x ∧ ∃ m, Reach f m v x ∧ m.moved = false,
      ⟨hv, 1, Reach.refl v, rfl⟩, ?_⟩
    rintro x ⟨hx, m, hr, hm⟩
    obtain ⟨hl, a, x', hrd, ha, hx'⟩ := hx.unfold
    rcases proof_merge_round.1 hrd with hi | ho
    · exact ⟨hl, a, x', hi, ha, hx', m * a, hr.tail hi, by simp [hm, ha]⟩
    · exact (hno ⟨m, x, a, x', hr, hm, ho, ha, hx'⟩).elim
  refine ⟨fun v => SilAt lab (mergeBody f) d v ∧ ∃ m, Reach (mergeBody f) m z v,
    ⟨hs, 1, Reach.refl z⟩, ?_⟩
  rintro v ⟨hv, mv, hzv⟩
  have hnf : ¬ SilAt lab f d v := fun h => hc ⟨mv, v, hzv, h⟩
  obtain ⟨m, w, m', v', hr, hm, he, hm', hv'⟩ := claim v hv hnf
  exact ⟨hv.unfold.1, m * m', v', mem_dagger_ex.2 ⟨m, w, m', hr, he, rfl⟩, by simp [hm, hm'], hv',
    _, hzv.trans ((proof_reach_inner hr).tail (proof_merge_round.2 (Or.inr he)))⟩

theorem proof_infM_inner {z : Z} (h : InfM f z) : InfM (mergeBody f) z :=
  InfM.map (t := fun z => z) (fun _ _ _ he => proof_merge_round.2 (Or.inl he)) h

theorem proof_infM_outer {z : Z} (h : InfM (dagger lab f) z) : InfM (mergeBody f) z := by
  refine ⟨fun v => InfM (dagger lab f) v, h, fun v hv => ?_⟩
  obtain ⟨m, v', hr, hm, hv'⟩ := hv.unfold
  exact ⟨m, v', proof_reach_outer hr, hm, hv'⟩

theorem proof_infM_merge (lab : E → Z → Prop) {z : Z} (hs : InfM (mergeBody f) z) :
    InfM (dagger lab f) z ∨ ∃ m w, Reach (mergeBody f) m z w ∧ InfM f w := by
  by_cases hc : ∃ m w, Reach (mergeBody f) m z w ∧ InfM f w
  · exact Or.inr hc
  refine Or.inl ?_
  have claim : ∀ u, InfM (mergeBody f) u → ¬ InfM f u →
      ∃ m w m' w', Reach f m u w ∧ (m', Sum.inl (Sum.inr w')) ∈ (f w).ex ∧
        InfM (mergeBody f) w' := by
    intro u hu hnf
    by_contra hno
    apply hnf
    refine ⟨fun x => InfM (mergeBody f) x ∧ ∃ m, Reach f m u x, ⟨hu, 1, Reach.refl u⟩, ?_⟩
    rintro x ⟨hx, m, hux⟩
    obtain ⟨a, x₁, hr, ha, hx₁⟩ := hx.unfold
    obtain ⟨m₁, y, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
    cases h1 with
    | refl => exact ⟨m₂, x₁, h2, by simpa using ha, hx₁, _, hux.trans h2⟩
    | @head c c' _ p _ hr1 hr2 =>
      obtain ⟨b₁, w, b₂, hw, he, rfl⟩ := mem_dagger_ex.1 hr1
      exact (hno ⟨m * b₁, w, b₂, p, hux.trans hw, he,
        InfM.of_reach ((proof_reach_outer hr2).trans (proof_reach_inner h2)) hx₁⟩).elim
  refine ⟨fun v => InfM (mergeBody f) v ∧ ∃ m, Reach (mergeBody f) m z v,
    ⟨hs, 1, Reach.refl z⟩, ?_⟩
  rintro v ⟨hv, mv, hzv⟩
  obtain ⟨a, v₁, hr, ha, hv₁⟩ := hv.unfold
  obtain ⟨m₁, u, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
  by_cases hm1 : m₁.marked = true
  · exact ⟨m₁, u, h1, hm1, InfM.of_reach (proof_reach_inner h2) hv₁, _, hzv.trans (proof_reach_outer h1)⟩
  · have hm2 : m₂.marked = true := by simpa [hm1] using ha
    have hnf : ¬ InfM f v₁ := fun h => hc ⟨_, v₁, hzv.trans hr, h⟩
    obtain ⟨m, w, m', w', hw, he, hw'⟩ := claim v₁ hv₁ hnf
    have hround : (m₂ * m * m', Sum.inr w') ∈ (dagger lab f u).ex :=
      mem_dagger_ex.2 ⟨m₂ * m, w, m', h2.trans hw, he, rfl⟩
    exact ⟨m₁ * (m₂ * m * m'), w', h1.tail hround, by simp [hm2], hw', _,
      hzv.trans (proof_reach_outer (h1.tail hround))⟩

theorem proof_dagger_codiag (lab : E → Z → Prop) (f : Z → Obs E ((Y ⊕ Z) ⊕ Z))
    (hf : ∀ z m z', (m, Sum.inr z') ∈ (f z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    (z : Z) : dagger lab (dagger lab f) z = dagger lab (mergeBody f) z := by
  refine ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨a, z₁, b, hr, he, rfl⟩
      obtain ⟨b₁, z₂, b₂, hr2, he2, rfl⟩ := mem_dagger_ex.1 he
      exact ⟨a * b₁, z₂, b₂, (proof_reach_outer hr).trans (proof_reach_inner hr2), proof_merge_exit.2 he2,
        (mul_assoc _ _ _).symm⟩
    · rintro ⟨a, z₂, b, hr, he, rfl⟩
      obtain ⟨m₁, z₁, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
      exact ⟨m₁, z₁, m₂ * b, h1, mem_dagger_ex.2 ⟨m₂, z₂, b, h2, proof_merge_exit.1 he, rfl⟩,
        mul_assoc _ _ _⟩
  · constructor
    · rintro ⟨a, z₁, hr, hd | hd⟩
      · obtain ⟨b, z₂, hr2, hd2 | hd2⟩ := mem_dagger_dead.1 hd
        · exact ⟨_, z₂, (proof_reach_outer hr).trans (proof_reach_inner hr2),
            Or.inl ((proof_merge_dead (f := f) z₂).symm ▸ hd2)⟩
        · exact ⟨_, z₂, (proof_reach_outer hr).trans (proof_reach_inner hr2), Or.inr (proof_silAt_inner hd2)⟩
      · exact ⟨a, z₁, proof_reach_outer hr, Or.inr (proof_silAt_outer hf hd)⟩
    · rintro ⟨a, z₂, hr, hd | hd⟩
      · obtain ⟨m₁, z₁, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
        exact ⟨m₁, z₁, h1, Or.inl (mem_dagger_dead.2 ⟨m₂, z₂, h2, Or.inl (proof_merge_dead (f := f) z₂ ▸ hd)⟩)⟩
      · rcases proof_silAt_merge hd with hs | ⟨m, w, hzw, hs⟩
        · obtain ⟨m₁, z₁, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
          obtain ⟨-, m, w', hrd, -, hs'⟩ := hs.unfold
          obtain ⟨b₁, w, b₂, hw, he, rfl⟩ := mem_dagger_ex.1 hrd
          have hround : (m₂ * b₁ * b₂, Sum.inr w') ∈ (dagger lab f z₁).ex :=
            mem_dagger_ex.2 ⟨m₂ * b₁, w, b₂, h2.trans hw, he, rfl⟩
          exact ⟨_, w', h1.tail hround, Or.inr hs'⟩
        · obtain ⟨c₁, u, c₂, k1, k2, -⟩ := proof_reach_merge (lab := lab) (hr.trans hzw)
          exact ⟨c₁, u, k1, Or.inl (mem_dagger_dead.2 ⟨c₂, w, k2, Or.inr hs⟩)⟩
  · constructor
    · rintro (⟨a, z₁, hr, hd⟩ | hd)
      · rcases dagger_inf.1 hd with ⟨b, z₂, hr2, hd2⟩ | hd2
        · exact Or.inl ⟨_, z₂, (proof_reach_outer hr).trans (proof_reach_inner hr2), (proof_merge_inf z₂).2 hd2⟩
        · exact Or.inr (InfM.of_reach (proof_reach_outer hr) (proof_infM_inner hd2))
      · exact Or.inr (proof_infM_outer hd)
    · rintro (⟨a, z₂, hr, hd⟩ | hd)
      · obtain ⟨m₁, z₁, m₂, h1, h2, rfl⟩ := proof_reach_merge (lab := lab) hr
        exact Or.inl ⟨m₁, z₁, h1, Or.inl ⟨m₂, z₂, h2, (proof_merge_inf z₂).1 hd⟩⟩
      · rcases proof_infM_merge lab hd with hs | ⟨m, w, hzw, hs⟩
        · exact Or.inr hs
        · obtain ⟨c₁, u, c₂, k1, k2, -⟩ := proof_reach_merge (lab := lab) hzw
          exact Or.inl ⟨c₁, u, k1, Or.inr (InfM.of_reach k2 hs)⟩

end Obs

end SSA.Seg
