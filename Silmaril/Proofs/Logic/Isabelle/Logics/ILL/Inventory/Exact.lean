module

public import Silmaril.Logic.Isabelle.Logics.ILL.Inventory.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory

open Silmaril.Logic.Isabelle.Logics.ILL
open Inventory

theorem locallySound : system.LocallySound observes := by
  intro p r ps c hr hp
  cases hr <;> simp [observes, accounts, Plain, List.count_cons] at hp ⊢ <;> grind

private theorem snoc (g : Context) : g = [] ∨ ∃ l a, g = l ++ [a] := by
  simpa [List.concat_eq_append] using g.eq_nil_or_concat

/-- Remove the last plain requirement with its matching supply. For a
banged requirement, peel off surplus copies of its body before removing
the bang. Rotation exposes the selected copy to context2. -/
private theorem context (f g : Context) (h : ∀ p, accounts p f g) :
    system.derives [] (.ctx f g) := by
  classical
  rcases snoc g with rfl | ⟨g, a, rfl⟩
  · cases f with
    | nil => exact inferReleased (.context1 []) (by simp)
    | cons a f =>
      have hn : ¬ Plain a := by
        intro ha
        have he := (h a ha).2 (by simp)
        simp at he
      obtain ⟨b, rfl⟩ : ∃ b, a = .bang b := by simpa [Plain] using hn
      have step := context f [] (by
        intro p hp
        simpa [List.count_cons, Ne.symm (hp b)] using h p hp)
      exact inferReleased (.context4b [] f [] b) (List.forall_mem_singleton.mpr step)
  · by_cases ha : Plain a
    · have hm : a ∈ f := List.count_pos_iff.mp
        (lt_of_lt_of_le (List.count_pos_iff.mpr (by simp)) (h a ha).1)
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hm
      have step := context (l ++ r) g (by
        intro p hp
        have he := h p hp
        have hn := ha p
        simp [List.count_cons] at he ⊢
        grind)
      exact inferReleased (.context3 l r g [] a) (by simpa using step)
    · obtain ⟨b, rfl⟩ : ∃ b, a = .bang b := by simpa [Plain] using ha
      by_cases extra : Plain b ∧ g.count b < f.count b
      · have hm : b ∈ f := List.count_pos_iff.mp (by omega)
        obtain ⟨l, r, rfl⟩ := List.append_of_mem hm
        have step := context (r ++ l) (g ++ [.bang b]) (by
          intro p hp
          have he := h p hp
          have hn := hp b
          simp [List.count_cons] at he extra ⊢
          grind)
        have added := inferReleased (.context2 (r ++ l) [] g b) (by simpa using step)
        have rotated := inferReleased (.context5 r (l ++ [b]) (g ++ [.bang b])) (by simpa using added)
        simpa using rotated
      · have step := context f g (by
          intro p hp
          have he := h p hp
          have hn := hp b
          simp [Ne.symm hn] at he
          refine ⟨he.1, fun hn => ?_⟩
          by_cases eq : p = b
          · subst p
            exact Nat.le_antisymm (Nat.le_of_not_gt (fun ht => extra ⟨hp, ht⟩)) he.1
          · exact he.2 hn eq)
        exact inferReleased (.context4a f g [] b) (by simpa using step)
termination_by f.length + g.length
decreasing_by
  all_goals simp_all
  all_goals omega

private theorem promotion (g h : Context) (a : Formula) (hb : ∀ p ∈ h, ∃ b, p = .bang b) :
    system.derives [] (.prom g h a) := by
  induction h using List.reverseRecOn generalizing g with
  | nil =>
    exact inferReleased (.promote0 g a) (List.forall_mem_singleton.mpr (arbitrary_sequent g a))
  | append_singleton h p ih =>
    obtain ⟨b, rfl⟩ := hb p (by simp)
    have d := ih (.bang b :: g) (fun x hx => hb x (List.mem_append_left _ hx))
    exact inferReleased (.promote1 b g h a) (List.forall_mem_singleton.mpr d)

theorem complete {j : Judgment} (h : ∀ p, observes p j) : system.derives [] j := by
  cases j with
  | seq g a => exact arbitrary_sequent g a
  | ctx f g => exact context f g h
  | prom g t a => exact promotion g t a (h .zero)

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory
