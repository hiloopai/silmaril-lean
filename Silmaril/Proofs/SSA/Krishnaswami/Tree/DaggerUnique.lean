module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/DaggerUnique.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem proof_bind_eq_bot {t : Tree R X} {k : X → Tree R Y} (h : bind t k = ⊥) :
    t = ⊥ ∨ ∃ x, t = ret x ∧ k x = ⊥ := by
  rcases t.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · rw [ret_bind] at h
    exact Or.inr ⟨x, rfl, h⟩
  · rw [bind_node] at h
    exact (bot_ne_node a _ h.symm).elim

theorem proof_eq_of_silent_of_fix {c : X → Tree R (Y ⊕ X)} {H : X → Tree R Y}
    (hfix : ∀ x, H x = bind (c x) (Sum.elim ret H)) {x x' : X} (h : Silent c x x') :
    H x = H x' := by
  induction h with
  | refl x => rfl
  | step h _ ih => rw [hfix, h, ret_bind]; exact ih

theorem proof_eq_dagger_of_fix {c : X → Tree R (Y ⊕ X)} {H : X → Tree R Y}
    (hfix : ∀ x, H x = bind (c x) (Sum.elim ret H)) (hbot : ∀ x, dagger c x = ⊥ → H x = ⊥)
    (x : X) : H x = dagger c x := by
  refine eq_of_bisim (fun u u' => ∃ t : Tree R (Y ⊕ X),
    u = bind t (Sum.elim ret H) ∧ u' = bind t (Sum.elim ret (dagger c))) ?_
    ⟨c x, hfix x, dagger_fix c x⟩
  -- a tree that is not a return to the loop
  have key : ∀ t : Tree R (Y ⊕ X), (∀ x', t ≠ ret (Sum.inr x')) →
      (bind t (Sum.elim ret H) = ⊥ ∧ bind t (Sum.elim ret (dagger c)) = ⊥) ∨
      (∃ y, bind t (Sum.elim ret H) = ret y ∧ bind t (Sum.elim ret (dagger c)) = ret y) ∨
      ∃ (a : Act) (κ κ' : R a → Tree R Y), bind t (Sum.elim ret H) = node a κ ∧
        bind t (Sum.elim ret (dagger c)) = node a κ' ∧ ∀ b, ∃ t' : Tree R (Y ⊕ X),
          κ b = bind t' (Sum.elim ret H) ∧ κ' b = bind t' (Sum.elim ret (dagger c)) := by
    intro t ht
    rcases t.cases with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Or.inl ⟨bot_bind _, bot_bind _⟩
    · cases z with
      | inl y => exact Or.inr (Or.inl ⟨y, ret_bind _ _, ret_bind _ _⟩)
      | inr x' => exact (ht x' rfl).elim
    · exact Or.inr (Or.inr ⟨a, _, _, bind_node _ _ _, bind_node _ _ _, fun b => ⟨κ b, rfl, rfl⟩⟩)
  rintro _ _ ⟨t, rfl, rfl⟩
  by_cases ht : ∃ x', t = ret (Sum.inr x')
  · obtain ⟨x', rfl⟩ := ht
    have e1 : bind (ret (Sum.inr x') : Tree R (Y ⊕ X)) (Sum.elim ret H) = H x' := ret_bind _ _
    have e2 : bind (ret (Sum.inr x') : Tree R (Y ⊕ X)) (Sum.elim ret (dagger c)) = dagger c x' :=
      ret_bind _ _
    rw [e1, e2]
    by_cases hb : dagger c x' = ⊥
    · exact Or.inr (Or.inl ⟨hbot x' hb, hb⟩)
    · obtain ⟨x'', hs, hne, he⟩ := dagger_ne_bot hb
      rw [proof_eq_of_silent_of_fix hfix hs, he, hfix x'', dagger_fix c x'']
      exact Or.inr (key (c x'') hne)
  · exact Or.inr (key t fun x' h => ht ⟨x', h⟩)

end Tree

end SSA
