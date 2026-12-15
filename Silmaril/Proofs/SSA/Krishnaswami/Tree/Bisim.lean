module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Bisim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u}

theorem proof_eq_of_bisim (B : Tree R X → Tree R X → Prop)
    (hB : ∀ t t', B t t' → t = t' ∨ (t = ⊥ ∧ t' = ⊥) ∨ (∃ x, t = ret x ∧ t' = ret x) ∨
      ∃ (a : Act) (κ κ' : R a → Tree R X), t = node a κ ∧ t' = node a κ' ∧ ∀ b, B (κ b) (κ' b))
    {t t' : Tree R X} (h : B t t') : t = t' := by
  have key : ∀ (p : Path R) (t t' : Tree R X), (t = t' ∨ B t t') → t.val p = t'.val p := by
    intro p
    induction p with
    | nil =>
      rintro t t' (rfl | h)
      · rfl
      · rcases hB t t' h with rfl | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨a, κ, κ', rfl, rfl, -⟩
        · rfl
        · rfl
        · rfl
        · simp [node, Raw.node, val, mk]
    | cons s p ih =>
      rintro t t' (rfl | h)
      · rfl
      · rcases hB t t' h with rfl | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨a, κ, κ', rfl, rfl, hκ⟩
        · rfl
        · rfl
        · rfl
        · obtain ⟨a', r⟩ := s
          by_cases ha : a' = a
          · subst ha
            have := ih (κ r) (κ' r) (Or.inr (hκ r))
            simpa [node, Raw.node, val, mk] using this
          · simp [node, Raw.node, val, mk, ha]
  exact ext (funext fun p => key p t t' (Or.inr h))

end Tree

end SSA
