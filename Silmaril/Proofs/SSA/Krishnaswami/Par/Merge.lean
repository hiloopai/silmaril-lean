module

public import Silmaril.SSA.Krishnaswami.Par.Merge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Merge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {α β : Type*} (C : α → β → Prop)

variable {C}

namespace Cov

theorem proof_head {h : α} {hs : List α} {g : β} {gs : List β} (c : Cov C (h :: hs) (g :: gs)) :
    C h g := by
  cases c with
  | one hc => exact hc
  | step hc _ => exact hc
  | move hc _ => exact hc

theorem proof_replace_head {h h₀ : α} (hle : ∀ g, C h g → C h₀ g) {l : List α} {gs : List β}
    (c : Cov C l gs) : ∀ {tl : List α}, l = h :: tl → Cov C (h₀ :: tl) gs := by
  induction c with
  | one hc =>
    intro tl e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.one (hle _ hc)
  | step hc c _ =>
    intro tl e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.step (hle _ hc) c
  | move hc _ ih =>
    intro tl e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move (hle _ hc) (ih rfl)

theorem proof_drop_head {h h₁ : α} (hle : ∀ g, C h g → C h₁ g) {l : List α} {gs : List β}
    (c : Cov C l gs) : ∀ {tl : List α}, l = h :: h₁ :: tl → Cov C (h₁ :: tl) gs := by
  induction c with
  | one hc => intro tl e; simp at e
  | step hc c _ =>
    intro tl e
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    exact c
  | move hc _ ih =>
    intro tl e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move (hle _ hc) (ih rfl)

theorem proof_congr {a a' : α} {l l' : List α}
    (H : ∀ gs : List β, Cov C (a :: l) gs → Cov C (a' :: l') gs) (pre : List α) :
    ∀ gs : List β, Cov C (pre ++ a :: l) gs → Cov C (pre ++ a' :: l') gs := by
  induction pre with
  | nil => exact H
  | cons p pre ih =>
    have key : ∀ {m : List α} {gs : List β}, Cov C m gs → m = p :: (pre ++ a :: l) →
        Cov C (p :: (pre ++ a' :: l')) gs := by
      intro m gs c
      induction c with
      | one hc => intro e; cases pre <;> simp at e
      | step hc c _ =>
        intro e
        obtain ⟨rfl, e'⟩ := List.cons.inj e
        have c' := ih _ (e' ▸ c)
        cases hpre : pre ++ a' :: l' with
        | nil => cases pre <;> simp at hpre
        | cons b tl => rw [hpre] at c'; exact Cov.step hc c'
      | move hc _ ih' =>
        intro e
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact Cov.move hc (ih' rfl)
    exact fun gs c => key c rfl

theorem proof_drop_of_le_left {h₀ h h₁ : α} (hle : ∀ g, C h g → C h₀ g) {tl : List α} {l : List α}
    {gs : List β} (c : Cov C l gs) : l = h₀ :: h :: h₁ :: tl → Cov C (h₀ :: h₁ :: tl) gs := by
  induction c with
  | one hc => intro e; simp at e
  | step hc c _ =>
    intro e
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    exact c.proof_replace_head hle e'
  | move hc _ ih =>
    intro e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move hc (ih rfl)

theorem proof_drop_of_le_right {h₀ h h₁ : α} (hle : ∀ g, C h g → C h₁ g) {tl : List α} {l : List α}
    {gs : List β} (c : Cov C l gs) : l = h₀ :: h :: h₁ :: tl → Cov C (h₀ :: h₁ :: tl) gs := by
  induction c with
  | one hc => intro e; simp at e
  | step hc c _ =>
    intro e
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    exact Cov.step hc (c.proof_drop_head hle e')
  | move hc _ ih =>
    intro e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move hc (ih rfl)

theorem proof_insert_of_ge_left {h₀ h h₁ : α} (hge : ∀ g, C h₀ g → C h g) {tl : List α}
    {l : List α} {gs : List β} (c : Cov C l gs) :
    l = h₀ :: h₁ :: tl → Cov C (h₀ :: h :: h₁ :: tl) gs := by
  induction c with
  | one hc => intro e; simp at e
  | step hc c _ =>
    intro e
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    exact Cov.step hc (Cov.step (hge _ hc) c)
  | move hc _ ih =>
    intro e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move hc (ih rfl)

theorem proof_insert_of_ge_right {h₀ h h₁ : α} (hge : ∀ g, C h₁ g → C h g) {tl : List α}
    {l : List α} {gs : List β} (c : Cov C l gs) :
    l = h₀ :: h₁ :: tl → Cov C (h₀ :: h :: h₁ :: tl) gs := by
  induction c with
  | one hc => intro e; simp at e
  | step hc c _ =>
    intro e
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e'
    exact Cov.step hc (Cov.step (hge _ c.proof_head) c)
  | move hc _ ih =>
    intro e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact Cov.move hc (ih rfl)

end Cov

end SSA
