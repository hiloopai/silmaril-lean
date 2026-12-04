module

public import Silmaril.Prelude.PossibleString.Transform.Defs

@[expose] public section

open Classical

namespace Silmaril.PossibleString

universe u

variable {α : Type u}

theorem determinize_le (x : Set α) : determinize x ⊆ x := by
  by_cases h : x.Subsingleton <;> simp [determinize, h]

theorem le_topize (x : Set α) : x ⊆ topize x := by
  by_cases h : x.Subsingleton <;> simp [topize, h]

theorem le_totalize (x : Set α) : x ⊆ totalize x := by
  by_cases h : x.Nonempty <;> simp [totalize, h]

theorem determinize_idem (x : Set α) : determinize (determinize x) = determinize x := by
  by_cases h : x.Subsingleton <;> simp [determinize, h]

theorem topize_idem (x : Set α) : topize (topize x) = topize x := by
  by_cases h : x.Subsingleton <;> simp [topize, h]

theorem totalize_idem (x : Set α) : totalize (totalize x) = totalize x := by
  by_cases h : x.Nonempty <;> simp [totalize, h]

theorem support_determinize (p : Point α) :
    support (determinizeAll p) = {i | (p i).Nonempty ∧ (p i).Subsingleton} := by
  ext i
  simp [support, determinizeAll, all, guarded, determinize]
  by_cases h : (p i).Subsingleton <;> simp [h]

theorem support_topize_of_nonempty [Nonempty α] (p : Point α) :
    support (topizeAll p) = {i | (p i).Nonempty ∨ ¬(p i).Subsingleton} := by
  ext i
  by_cases hn : (p i).Nonempty
  · by_cases hs : (p i).Subsingleton <;> simp [support, topizeAll, all, guarded, topize, hn, hs]
  · have he : p i = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [support, topizeAll, all, guarded, topize, he]

theorem support_totalize [Nonempty α] (p : Point α) : support (totalizeAll p) = Set.univ := by
  ext i
  by_cases hn : (p i).Nonempty <;> simp [support, totalizeAll, all, guarded, totalize, hn]

theorem support_guarded_of_outside {g : Set Nat} {f : Set α → Set α} {p : Point α}
    {i : Nat} (hi : i ∉ g) : i ∈ support (guarded g f p) ↔ i ∈ support p := by
  simp [support, guarded, hi]

theorem guarded_apply_inside {g : Set Nat} {f : Set α → Set α} {p : Point α}
    {i : Nat} (hi : i ∈ g) : guarded g f p i = f (p i) := by simp [guarded, hi]

theorem guarded_apply_outside {g : Set Nat} {f : Set α → Set α} {p : Point α}
    {i : Nat} (hi : i ∉ g) : guarded g f p i = p i := by simp [guarded, hi]

theorem determinizeOn_le (g : Set Nat) (p : Point α) : determinizeOn g p ≤ p := by
  intro i x hx
  by_cases hi : i ∈ g
  · have hx' : x ∈ determinize (p i) := by simpa [determinizeOn, guarded, hi] using hx
    exact determinize_le (p i) hx'
  · simpa [determinizeOn, guarded, hi] using hx

theorem le_topizeOn (g : Set Nat) (p : Point α) : p ≤ topizeOn g p := by
  intro i x hx
  by_cases hi : i ∈ g
  · simpa [topizeOn, guarded, hi] using le_topize (p i) hx
  · simpa [topizeOn, guarded, hi] using hx

theorem le_totalizeOn (g : Set Nat) (p : Point α) : p ≤ totalizeOn g p := by
  intro i x hx
  by_cases hi : i ∈ g
  · simpa [totalizeOn, guarded, hi] using le_totalize (p i) hx
  · simpa [totalizeOn, guarded, hi] using hx

theorem guarded_idem {g : Set Nat} {f : Set α → Set α}
    (hf : ∀ x, f (f x) = f x) (p : Point α) : guarded g f (guarded g f p) = guarded g f p := by
  funext i
  by_cases hi : i ∈ g
  · simp [guarded, hi, hf]
  · simp [guarded, hi]

theorem determinizeOn_idem (g : Set Nat) (p : Point α) :
    determinizeOn g (determinizeOn g p) = determinizeOn g p :=
  guarded_idem determinize_idem p

theorem topizeOn_idem (g : Set Nat) (p : Point α) :
    topizeOn g (topizeOn g p) = topizeOn g p :=
  guarded_idem topize_idem p

theorem totalizeOn_idem (g : Set Nat) (p : Point α) :
    totalizeOn g (totalizeOn g p) = totalizeOn g p :=
  guarded_idem totalize_idem p

theorem topize_mono {x y : Set α} (h : x ⊆ y) : topize x ⊆ topize y := by
  by_cases hx : x.Subsingleton
  · by_cases hy : y.Subsingleton <;> simp [topize, hx, hy, h]
  · by_cases hy : y.Subsingleton
    · exact False.elim (hx (fun a ha b hb => hy (h ha) (h hb)))
    · simp [topize, hx, hy]

theorem topizeAll_mono {p q : Point α} (h : p ≤ q) : topizeAll p ≤ topizeAll q := by
  intro i x hx
  simpa [topizeAll, all, guarded] using topize_mono (h i)
    (by simpa [topizeAll, all, guarded] using hx)

theorem topizeOn_mono {g : Set Nat} {p q : Point α} (h : p ≤ q) :
    topizeOn g p ≤ topizeOn g q := by
  intro i x hx
  by_cases hi : i ∈ g
  · simpa [topizeOn, guarded, hi] using topize_mono (h i) (by simpa [topizeOn, guarded, hi] using hx)
  · simpa [topizeOn, guarded, hi] using (h i (by simpa [topizeOn, guarded, hi] using hx))

theorem determinize_topize (x : Set α) : determinize (topize x) = determinize x := by
  by_cases h : x.Subsingleton
  · simp [determinize, topize, h]
  · have hu : ¬(Set.univ : Set α).Subsingleton := by
      intro hu
      exact h (fun a ha b hb => hu (Set.mem_univ a) (Set.mem_univ b))
    simp [determinize, topize, h, hu]

theorem topize_determinize (x : Set α) : topize (determinize x) = determinize x := by
  by_cases h : x.Subsingleton <;> simp [determinize, topize, h]

theorem totalize_topize_iff (x : Set α) :
    totalize (topize x) = totalize x ↔ x.Subsingleton ∨ x = Set.univ := by
  constructor
  · intro h
    by_cases hs : x.Subsingleton
    · exact Or.inl hs
    · by_cases hn : x.Nonempty
      · exact Or.inr (by simpa [topize, totalize, hs, hn] using h.symm)
      · have he : x = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
        subst x
        exact Or.inl (by simp)
  · rintro (hs | rfl)
    · by_cases hn : x.Nonempty <;> simp [topize, totalize, hs, hn]
    · simp [topize, totalize]

theorem topize_totalize_iff (x : Set α) :
    topize (totalize x) = totalize x ↔ x = Set.univ ∨ x.Subsingleton := by
  constructor
  · intro h
    by_cases hn : x.Nonempty
    · by_cases hs : x.Subsingleton
      · exact Or.inr hs
      · exact Or.inl (by simpa [topize, totalize, hn, hs] using h.symm)
    · exact Or.inr (by simp [Set.not_nonempty_iff_eq_empty.mp hn])
  · rintro (rfl | hs)
    · simp [topize, totalize]
    · by_cases hn : x.Nonempty <;> simp [topize, totalize, hs, hn]

theorem totalize_determinize_of_univ_not_subsingleton_of_nonempty
    (_hu : ¬(Set.univ : Set α).Subsingleton) (x : Set α) (hn : x.Nonempty) :
    totalize (determinize x) = topize x := by
  by_cases hs : x.Subsingleton
  · simp [determinize, totalize, topize, hs, hn]
  · simp [determinize, totalize, topize, hs]

theorem determinize_totalize_of_univ_not_subsingleton
    (hu : ¬(Set.univ : Set α).Subsingleton) (x : Set α) :
    determinize (totalize x) = determinize x := by
  by_cases hn : x.Nonempty
  · by_cases hs : x.Subsingleton <;> simp [determinize, totalize, hn, hs]
  · have he : x = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst x
    have hdu : determinize (Set.univ : Set α) = ∅ := by
      by_cases hs : (Set.univ : Set α).Subsingleton
      · exact False.elim (hu hs)
      · simp [determinize, hs]
    simpa [totalize, determinize] using hdu

theorem determinize_totalize_of_empty
    (hu : (Set.univ : Set α) = ∅) (x : Set α) :
    determinize (totalize x) = determinize x := by
  by_cases hn : x.Nonempty
  · by_cases hs : x.Subsingleton <;> simp [determinize, totalize, hn, hs]
  · have he : x = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst x
    have hne : ¬(Set.univ : Set α).Nonempty := by
      rw [hu]
      simp
    rw [show totalize (∅ : Set α) = Set.univ by simp [totalize], hu]

theorem totalize_determinize_characterization (x : Set α) :
    totalize (determinize x) = if x.Subsingleton ∧ x.Nonempty then x else Set.univ := by
  by_cases hs : x.Subsingleton
  · by_cases hn : x.Nonempty <;> simp [determinize, totalize, hs, hn]
  · simp [determinize, totalize, hs]

theorem determinize_fixed_iff (x : Set α) : determinize x = x ↔ x.Subsingleton := by
  constructor
  · intro h
    by_contra hs
    have he : x = ∅ := by simpa [determinize, hs] using h.symm
    subst x
    exact hs (by simp)
  · intro h
    simp [determinize, h]

theorem topize_fixed_iff (x : Set α) : topize x = x ↔ x.Subsingleton ∨ x = Set.univ := by
  constructor
  · intro h
    by_cases hs : x.Subsingleton
    · exact Or.inl hs
    · exact Or.inr (by simpa [topize, hs] using h.symm)
  · rintro (hs | rfl)
    · simp [topize, hs]
    · simp [topize]

theorem totalize_fixed_iff_of_nonempty [Nonempty α] (x : Set α) :
    totalize x = x ↔ x.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he : x = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [totalize, he] at h
  · intro h
    simp [totalize, h]

theorem topize_fixed_point_iff (p : Point α) : topizeAll p = p ↔
    ∀ i, (p i).Subsingleton ∨ p i = Set.univ := by
  constructor
  · intro h i
    apply (topize_fixed_iff (p i)).mp
    simpa [topizeAll, all, guarded] using congrFun h i
  · intro h
    funext i
    simpa [topizeAll, all, guarded] using (topize_fixed_iff (p i)).mpr (h i)

theorem determinize_topize_all (p : Point α) : determinizeAll (topizeAll p) = determinizeAll p := by
  funext i
  simpa [determinizeAll, topizeAll, all, guarded] using determinize_topize (p i)

theorem topize_determinize_all (p : Point α) : topizeAll (determinizeAll p) = determinizeAll p := by
  funext i
  simpa [topizeAll, determinizeAll, all, guarded] using topize_determinize (p i)

theorem determinize_totalize_all_of_univ_not_subsingleton
    (hu : ¬(Set.univ : Set α).Subsingleton) (p : Point α) :
    determinizeAll (totalizeAll p) = determinizeAll p := by
  funext i
  simpa [determinizeAll, totalizeAll, all, guarded] using
    determinize_totalize_of_univ_not_subsingleton hu (p i)

end Silmaril.PossibleString
