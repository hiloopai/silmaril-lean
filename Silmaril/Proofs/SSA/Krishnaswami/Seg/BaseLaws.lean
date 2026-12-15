module

public import Silmaril.SSA.Krishnaswami.Seg.BaseLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

theorem proof_dagger_fix (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (z : Z) :
    dagger lab f z = bind (f z) (Sum.elim ret (dagger lab f)) := by
  refine ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨a, z₁, b, hr, he, rfl⟩
      cases hr with
      | refl => exact ⟨b, Sum.inl y, 1, he, mem_ret_ex.2 ⟨rfl, rfl⟩, by simp⟩
      | @head a₁ a₂ _ w _ hr1 hr2 =>
        exact ⟨a₁, Sum.inr w, a₂ * b, hr1, ⟨a₂, z₁, b, hr2, he, rfl⟩, mul_assoc a₁ a₂ b⟩
    · rintro ⟨m₁, e, m₂, he, h2, rfl⟩
      rcases e with y' | w
      · obtain ⟨rfl, rfl⟩ := mem_ret_ex.1 h2
        exact ⟨1, z, m₁, Reach.refl z, he, by simp⟩
      · obtain ⟨a, z₁, b, hr, hb, rfl⟩ := h2
        exact ⟨m₁ * a, z₁, b, Reach.head he hr, hb, (mul_assoc _ _ _).symm⟩
  · constructor
    · rintro ⟨a, z₁, hr, h⟩
      cases hr with
      | refl =>
        rcases h with h | h
        · exact Or.inl h
        · obtain ⟨-, m, z', hr, -, hs⟩ := h.unfold
          exact Or.inr ⟨m, Sum.inr z', hr, 1, z', Reach.refl z', Or.inr hs⟩
      | @head a₁ a₂ _ w _ hr1 hr2 => exact Or.inr ⟨a₁, Sum.inr w, hr1, a₂, z₁, hr2, h⟩
    · rintro (h | ⟨m, e, he, h⟩)
      · exact ⟨1, z, Reach.refl z, Or.inl h⟩
      · rcases e with y' | w
        · exact h.elim
        · obtain ⟨a, z₁, hr, h'⟩ := h
          exact ⟨m * a, z₁, Reach.head he hr, h'⟩
  · constructor
    · rintro (⟨a, z₁, hr, h⟩ | h)
      · cases hr with
        | refl => exact Or.inl h
        | @head a₁ a₂ _ w _ hr1 hr2 =>
          exact Or.inr ⟨a₁, Sum.inr w, hr1, Or.inl ⟨a₂, z₁, hr2, h⟩⟩
      · obtain ⟨m, z', hr, h'⟩ := h.unfold_round
        exact Or.inr ⟨m, Sum.inr z', hr, Or.inr h'⟩
    · rintro (h | ⟨m, e, he, h⟩)
      · exact Or.inl ⟨1, z, Reach.refl z, h⟩
      · rcases e with y' | w
        · exact h.elim
        · rcases h with ⟨a, z₁, hr, h'⟩ | h
          · exact Or.inl ⟨m * a, z₁, Reach.head he hr, h'⟩
          · exact Or.inr (InfM.of_reach (Reach.single he) h)

section Nat

variable {Y' : Type*} (f : Z → Obs E (Y ⊕ Z)) (g : Y → Obs E Y')

variable {f g}

theorem proof_natBody_round {m : Mark} {z z' : Z} :
    (m, Sum.inr z') ∈ (natBody f g z).ex ↔ (m, Sum.inr z') ∈ (f z).ex := by
  constructor
  · rintro ⟨m₁, e, m₂, he, h2, rfl⟩
    rcases e with y | w
    · obtain ⟨_, _, _, -, h3, -⟩ := h2
      exact absurd (mem_ret_ex.1 h3).2 (by simp)
    · obtain ⟨rfl, h3⟩ := mem_ret_ex.1 h2
      obtain rfl := Sum.inr.inj h3
      simpa using he
  · exact fun h => ⟨m, Sum.inr z', 1, h, mem_ret_ex.2 ⟨rfl, rfl⟩, (mul_one m).symm⟩

theorem proof_natBody_exit {m : Mark} {z : Z} {y' : Y'} :
    (m, Sum.inl y') ∈ (natBody f g z).ex ↔
      ∃ m₁ y m₂, (m₁, Sum.inl y) ∈ (f z).ex ∧ (m₂, y') ∈ (g y).ex ∧ m = m₁ * m₂ := by
  constructor
  · rintro ⟨m₁, e, m₂, he, h2, rfl⟩
    rcases e with y | w
    · obtain ⟨a, y'', b, h3, h4, rfl⟩ := h2
      obtain ⟨rfl, h5⟩ := mem_ret_ex.1 h4
      obtain rfl := Sum.inl.inj h5
      exact ⟨m₁, y, a, he, h3, by simp⟩
    · exact absurd (mem_ret_ex.1 h2).2 (by simp)
  · rintro ⟨m₁, y, m₂, he, h2, rfl⟩
    exact ⟨m₁, Sum.inl y, m₂, he, ⟨m₂, y', 1, h2, mem_ret_ex.2 ⟨rfl, rfl⟩, (mul_one m₂).symm⟩, rfl⟩

theorem proof_natBody_dead {d : E} {z : Z} :
    d ∈ (natBody f g z).dead ↔ d ∈ (f z).dead ∨ ∃ m y, (m, Sum.inl y) ∈ (f z).ex ∧ d ∈ (g y).dead := by
  constructor
  · rintro (h | ⟨m, e, he, h⟩)
    · exact Or.inl h
    · rcases e with y | w
      · rcases h with h | ⟨_, _, -, h⟩
        · exact Or.inr ⟨m, y, he, h⟩
        · exact h.elim
      · exact h.elim
  · rintro (h | ⟨m, y, he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, Sum.inl y, he, Or.inl h⟩

theorem proof_natBody_inf {z : Z} :
    (natBody f g z).inf ↔ (f z).inf ∨ ∃ m y, (m, Sum.inl y) ∈ (f z).ex ∧ (g y).inf := by
  constructor
  · rintro (h | ⟨m, e, he, h⟩)
    · exact Or.inl h
    · rcases e with y | w
      · rcases h with h | ⟨_, _, -, h⟩
        · exact Or.inr ⟨m, y, he, h⟩
        · exact h.elim
      · exact h.elim
  · rintro (h | ⟨m, y, he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, Sum.inl y, he, Or.inl h⟩

theorem proof_natBody_reach {m : Mark} {z z' : Z} : Reach (natBody f g) m z z' ↔ Reach f m z z' :=
  ⟨Reach.map (t := fun z => z) fun _ _ _ h => proof_natBody_round.1 h,
    Reach.map (t := fun z => z) fun _ _ _ h => proof_natBody_round.2 h⟩

theorem proof_natBody_silAt {lab : E → Z → Prop} {d : E} {z : Z} :
    SilAt lab (natBody f g) d z ↔ SilAt lab f d z :=
  ⟨SilAt.map (t := fun z => z) (fun _ _ h => h) fun _ _ _ h => proof_natBody_round.1 h,
    SilAt.map (t := fun z => z) (fun _ _ h => h) fun _ _ _ h => proof_natBody_round.2 h⟩

theorem proof_natBody_infM {z : Z} : InfM (natBody f g) z ↔ InfM f z :=
  ⟨InfM.map (t := fun z => z) fun _ _ _ h => proof_natBody_round.1 h,
    InfM.map (t := fun z => z) fun _ _ _ h => proof_natBody_round.2 h⟩

theorem proof_dagger_nat (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (g : Y → Obs E Y') (z : Z) :
    bind (dagger lab f z) g = dagger lab (natBody f g) z := by
  refine ext' (fun m y' => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨_, y, m₂, ⟨a, z₁, b, hr, hb, rfl⟩, hg, rfl⟩
      exact ⟨a, z₁, b * m₂, proof_natBody_reach.2 hr, proof_natBody_exit.2 ⟨b, y, m₂, hb, hg, rfl⟩,
        mul_assoc _ _ _⟩
    · rintro ⟨a, z₁, c, hr, hc, rfl⟩
      obtain ⟨b, y, m₂, hb, hg, rfl⟩ := proof_natBody_exit.1 hc
      exact ⟨a * b, y, m₂, ⟨a, z₁, b, proof_natBody_reach.1 hr, hb, rfl⟩, hg, (mul_assoc _ _ _).symm⟩
  · constructor
    · rintro (⟨a, z₁, hr, h | h⟩ | ⟨_, y, ⟨a, z₁, b, hr, hb, rfl⟩, h⟩)
      · exact ⟨a, z₁, proof_natBody_reach.2 hr, Or.inl (proof_natBody_dead.2 (Or.inl h))⟩
      · exact ⟨a, z₁, proof_natBody_reach.2 hr, Or.inr (proof_natBody_silAt.2 h)⟩
      · exact ⟨a, z₁, proof_natBody_reach.2 hr, Or.inl (proof_natBody_dead.2 (Or.inr ⟨b, y, hb, h⟩))⟩
    · rintro ⟨a, z₁, hr, h | h⟩
      · rcases proof_natBody_dead.1 h with h | ⟨b, y, hb, h⟩
        · exact Or.inl ⟨a, z₁, proof_natBody_reach.1 hr, Or.inl h⟩
        · exact Or.inr ⟨a * b, y, ⟨a, z₁, b, proof_natBody_reach.1 hr, hb, rfl⟩, h⟩
      · exact Or.inl ⟨a, z₁, proof_natBody_reach.1 hr, Or.inr (proof_natBody_silAt.1 h)⟩
  · constructor
    · rintro ((⟨a, z₁, hr, h⟩ | h) | ⟨_, y, ⟨a, z₁, b, hr, hb, rfl⟩, h⟩)
      · exact Or.inl ⟨a, z₁, proof_natBody_reach.2 hr, proof_natBody_inf.2 (Or.inl h)⟩
      · exact Or.inr (proof_natBody_infM.2 h)
      · exact Or.inl ⟨a, z₁, proof_natBody_reach.2 hr, proof_natBody_inf.2 (Or.inr ⟨b, y, hb, h⟩)⟩
    · rintro (⟨a, z₁, hr, h⟩ | h)
      · rcases proof_natBody_inf.1 h with h | ⟨b, y, hb, h⟩
        · exact Or.inl (Or.inl ⟨a, z₁, proof_natBody_reach.1 hr, h⟩)
        · exact Or.inr ⟨a * b, y, ⟨a, z₁, b, proof_natBody_reach.1 hr, hb, rfl⟩, h⟩
      · exact Or.inl (Or.inr (proof_natBody_infM.1 h))

theorem proof_dagger_map (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (t : Y → Y') (z : Z) :
    map t (dagger lab f z) = dagger lab (fun z => map (Sum.map t fun z' => z') (f z)) z := by
  rw [← bind_ret_eq_map, proof_dagger_nat]
  congr 1
  funext z
  unfold natBody
  rw [← bind_ret_eq_map]
  congr 1
  funext e
  cases e with
  | inl y => exact ret_bind _ _
  | inr z' => rfl

end Nat

section Unif

variable {Z' : Type*}

theorem proof_elim_ret_ret {A B C : Type*} (a : A → C) (b : B → C) :
    (Sum.elim (fun x => (ret (a x) : Obs E C)) fun y => ret (b y)) =
      fun e => ret (Sum.elim a b e) := by
  funext e
  cases e <;> rfl

theorem proof_dagger_unif (lab : E → Z → Prop) (lab' : E → Z' → Prop) (f : Z → Obs E (Y ⊕ Z))
    (g : Z' → Obs E (Y ⊕ Z')) (t : Z' → Z) (hlab : ∀ d z, lab d (t z) ↔ lab' d z)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z') : dagger lab f (t z) = dagger lab' g z := by
  have hf : ∀ z, f (t z) = map (Sum.elim Sum.inl fun z' => Sum.inr (t z')) (g z) := by
    intro z
    rw [h z, proof_elim_ret_ret, bind_ret_eq_map]
  have hexit : ∀ m z y, (m, Sum.inl y) ∈ (f (t z)).ex ↔ (m, Sum.inl y) ∈ (g z).ex := by
    intro m z y
    rw [hf z]
    constructor
    · rintro ⟨e, he, h2⟩
      rcases e with y' | w
      · obtain rfl := Sum.inl.inj h2
        exact he
      · exact absurd h2 (by simp)
    · exact fun he => ⟨Sum.inl y, he, rfl⟩
  have hmap : ∀ m z z', (m, Sum.inr z') ∈ (g z).ex → (m, Sum.inr (t z')) ∈ (f (t z)).ex := by
    intro m z z' he
    rw [hf z]
    exact ⟨Sum.inr z', he, rfl⟩
  have hcomap : ∀ m z w, (m, Sum.inr w) ∈ (f (t z)).ex →
      ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (g z).ex := by
    intro m z w he
    rw [hf z] at he
    obtain ⟨e, he, h2⟩ := he
    rcases e with y' | z'
    · exact absurd h2 (by simp)
    · exact ⟨z', (Sum.inr.inj h2).symm, he⟩
  have hdead : ∀ z, (f (t z)).dead = (g z).dead := fun z => by rw [hf z]; rfl
  have hinf : ∀ z, (f (t z)).inf ↔ (g z).inf := fun z => by rw [hf z]; exact Iff.rfl
  refine ext' (fun m y => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨a, w, b, hr, he, rfl⟩
      obtain ⟨z₁, rfl, hr'⟩ := Reach.comap hcomap hr
      exact ⟨a, z₁, b, hr', (hexit _ _ _).1 he, rfl⟩
    · rintro ⟨a, z₁, b, hr, he, rfl⟩
      exact ⟨a, t z₁, b, Reach.map hmap hr, (hexit _ _ _).2 he, rfl⟩
  · constructor
    · rintro ⟨a, w, hr, hd⟩
      obtain ⟨z₁, rfl, hr'⟩ := Reach.comap hcomap hr
      rcases hd with hd | hd
      · exact ⟨a, z₁, hr', Or.inl (hdead z₁ ▸ hd)⟩
      · exact ⟨a, z₁, hr', Or.inr (SilAt.comap (fun d z => (hlab d z).1) hcomap hd)⟩
    · rintro ⟨a, z₁, hr, hd⟩
      rcases hd with hd | hd
      · exact ⟨a, t z₁, Reach.map hmap hr, Or.inl ((hdead z₁).symm ▸ hd)⟩
      · exact ⟨a, t z₁, Reach.map hmap hr, Or.inr (SilAt.map (fun d z => (hlab d z).2) hmap hd)⟩
  · constructor
    · rintro (⟨a, w, hr, hd⟩ | hd)
      · obtain ⟨z₁, rfl, hr'⟩ := Reach.comap hcomap hr
        exact Or.inl ⟨a, z₁, hr', (hinf z₁).1 hd⟩
      · exact Or.inr (InfM.comap hcomap hd)
    · rintro (⟨a, z₁, hr, hd⟩ | hd)
      · exact Or.inl ⟨a, t z₁, Reach.map hmap hr, (hinf z₁).2 hd⟩
      · exact Or.inr (InfM.map hmap hd)

end Unif

theorem Reach.proof_mono {f g : Z → Obs E (Y ⊕ Z)} (h : ∀ z, Le (f z) (g z)) {m : Mark} {z z' : Z}
    (hr : Reach f m z z') : Reach g m z z' :=
  Reach.map (t := fun z => z) (fun _ z _ he => (h z).1 he) hr

theorem proof_dagger_mono (lab : E → Z → Prop) {f g : Z → Obs E (Y ⊕ Z)} (h : ∀ z, Le (f z) (g z))
    (z : Z) : Le (dagger lab f z) (dagger lab g z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, y⟩ ⟨a, z₁, b, hr, he, e⟩
    exact ⟨a, z₁, b, hr.proof_mono h, (h z₁).1 he, e⟩
  · rintro d ⟨a, z₁, hr, hd | hd⟩
    · exact ⟨a, z₁, hr.proof_mono h, Or.inl ((h z₁).2.1 hd)⟩
    · exact ⟨a, z₁, hr.proof_mono h, Or.inr
        (SilAt.map (t := fun z => z) (fun _ _ hl => hl) (fun _ z _ he => (h z).1 he) hd)⟩
  · rintro (⟨a, z₁, hr, hd⟩ | hd)
    · exact Or.inl ⟨a, z₁, hr.proof_mono h, (h z₁).2.2 hd⟩
    · exact Or.inr (InfM.map (t := fun z => z) (fun _ z _ he => (h z).1 he) hd)

end Obs

end SSA.Seg
