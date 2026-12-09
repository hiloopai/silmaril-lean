module

public import Silmaril.Semantics.MaurerMachine.Thms

public section

namespace Silmaril.Proofs.Semantics.MaurerMachine

open Silmaril.Semantics.MaurerMachine

variable (C : Computer) (f g : C.State → C.State)

theorem outputRegion_comp :
    C.outputRegion (g ∘ f) ⊆ C.outputRegion f ∪ C.outputRegion g := by
  rintro m ⟨s, hn⟩
  by_cases hf : (f s).val m = s.val m
  · exact Or.inr ⟨f s, fun hg => hn (hg.trans hf)⟩
  · exact Or.inl ⟨s, hf⟩

/-- To observe I after f one may read the inputs of f and the untouched part of I. -/
theorem agree_after (I : Set C.M) (s t : C.State)
    (h : C.Agree (C.inputRegion f ∪ (I \ C.outputRegion f)) s t) :
    C.Agree I (f s) (f t) := by
  intro m hm
  by_cases e : m ∈ C.outputRegion f
  · exact C.input_determines_output f s t (fun x hx => h x (.inl hx)) m e
  · rw [C.frame f s e, C.frame f t e]
    exact h m (.inr ⟨hm, e⟩)

theorem inputRegion_comp :
    C.inputRegion (g ∘ f) ⊆ C.inputRegion f ∪ (C.inputRegion g \ C.outputRegion f) := by
  apply (C.inputRegion_subset_iff _ _).2
  intro s t h m hm
  change (g (f s)).val m = (g (f t)).val m
  by_cases e : m ∈ C.outputRegion g
  · exact C.input_determines_output g _ _ (agree_after C f _ s t h) m e
  · rw [C.frame g _ e, C.frame g _ e]
    exact C.input_determines_output f s t (fun x hx => h x (.inl hx)) m
      ((outputRegion_comp C f g hm).resolve_right e)

theorem commute (ww : Disjoint (C.outputRegion f) (C.outputRegion g))
    (wr : Disjoint (C.outputRegion f) (C.inputRegion g))
    (rw : Disjoint (C.inputRegion f) (C.outputRegion g)) :
    g ∘ f = f ∘ g := by
  funext s
  apply Subtype.ext
  funext m
  change (g (f s)).val m = (f (g s)).val m
  by_cases hf : m ∈ C.outputRegion f
  · rw [C.frame g _ (Set.disjoint_left.mp ww hf)]
    exact C.input_determines_output f s (g s)
      (fun x hx => (C.frame g _ (Set.disjoint_left.mp rw hx)).symm) m hf
  · rw [C.frame f _ hf]
    by_cases hg : m ∈ C.outputRegion g
    · exact C.input_determines_output g (f s) s
        (fun x hx => C.frame f _ (Set.disjoint_left.mp wr.symm hx)) m hg
    · rw [C.frame g _ hg, C.frame g _ hg, C.frame f _ hf]

theorem reply_support (H : Machine) (a : H.A) :
    H.computer.support (H.reply a) ⊆ H.computer.inputRegion (H.step a) ∪
      ({H.cell a} \ H.computer.outputRegion (H.step a)) := by
  apply (H.computer.support_subset_iff _ _).2
  intro s t h
  apply H.encode_injective
  rw [← H.reply_spec, ← H.reply_spec]
  exact agree_after H.computer (H.step a) _ s t h (H.cell a) rfl

end Silmaril.Proofs.Semantics.MaurerMachine
