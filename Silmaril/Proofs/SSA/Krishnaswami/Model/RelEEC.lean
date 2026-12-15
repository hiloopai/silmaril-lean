module

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelEEC.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
The projection and injection arguments for products, coproducts, powers and
copowers of relations all reduce to taking fibers at points. These helpers
factor the pointwise extensionality proofs of `TypeModel.relModel`.
-/

public section

universe u

namespace SSA.TypeModel

theorem proof_rel_projection {X : Type u} (f g : X → Prop) (x : X)
    (h : (∃ y, f y ∧ y = x) = (∃ y, g y ∧ y = x)) : f x = g x := by
  exact propext ⟨fun hx => by
      obtain ⟨_, hy, rfl⟩ := h.mp ⟨_, hx, rfl⟩; exact hy,
    fun hx => by obtain ⟨_, hy, rfl⟩ := h.mpr ⟨_, hx, rfl⟩; exact hy⟩

theorem proof_rel_injection {X : Type u} (f g : X → Prop) (x : X)
    (h : (∃ y, y = x ∧ f y) = (∃ y, y = x ∧ g y)) : f x = g x := by
  exact propext ⟨fun hx => by
      obtain ⟨_, rfl, hy⟩ := h.mp ⟨_, rfl, hx⟩; exact hy,
    fun hx => by obtain ⟨_, rfl, hy⟩ := h.mpr ⟨_, rfl, hx⟩; exact hy⟩

theorem proof_rel_pair_ext {A B : Type u} (f g : A ⊕ B → Prop)
    (hl : ∀ a, (∃ y, f y ∧ y = .inl a) = (∃ y, g y ∧ y = .inl a))
    (hr : ∀ b, (∃ y, f y ∧ y = .inr b) = (∃ y, g y ∧ y = .inr b)) : f = g := by
  funext z
  cases z with
  | inl a => exact proof_rel_projection f g _ (hl a)
  | inr b => exact proof_rel_projection f g _ (hr b)

theorem proof_rel_copair_ext {A B Q : Type u} (f g : A ⊕ B → Q → Prop)
    (hl : ∀ a q, (∃ y, y = .inl a ∧ f y q) = (∃ y, y = .inl a ∧ g y q))
    (hr : ∀ b q, (∃ y, y = .inr b ∧ f y q) = (∃ y, y = .inr b ∧ g y q)) : f = g := by
  funext z q
  cases z with
  | inl a => exact proof_rel_injection (fun y => f y q) (fun y => g y q) _ (hl a q)
  | inr b => exact proof_rel_injection (fun y => f y q) (fun y => g y q) _ (hr b q)

end SSA.TypeModel
