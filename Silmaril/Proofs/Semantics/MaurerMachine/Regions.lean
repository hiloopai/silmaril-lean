module

public import Silmaril.Semantics.MaurerMachine.Defs

/-! Finite changes of admissible states, one memory cell at a time. -/

public section

namespace Silmaril.Proofs.Semantics.MaurerMachine

open Silmaril.Semantics.MaurerMachine

variable (C : Computer) {Y : Type*}

private theorem update_mem [DecidableEq C.M] (s t : C.State) (m : C.M) :
    Function.update s.val m (t.val m) ∈ C.S := by
  apply C.splice s t
  intro x
  by_cases h : x = m <;> simp [h]

theorem mem_iff (s : C.State) (v : C.M → C.B) :
    v ∈ C.S ↔ (∀ m, ∃ t : C.State, t.val m = v m) ∧ {m | s.val m ≠ v m}.Finite := by
  classical
  constructor
  · intro h
    exact ⟨fun _ => ⟨⟨v, h⟩, rfl⟩, C.finiteDiff s ⟨v, h⟩⟩
  rintro ⟨values, hd⟩
  suffices aux : ∀ D : Set C.M, D.Finite → ∀ s : C.State,
      (∀ m ∉ D, s.val m = v m) → v ∈ C.S by
    exact aux _ hd s (fun _ h => not_not.mp h)
  intro D hd
  induction D, hd using Set.Finite.induction_on with
  | empty =>
      intro s h
      rw [← funext (fun m => h m (by simp))]
      exact s.property
  | @insert m D _ _ ih =>
      intro s h
      obtain ⟨t, ht⟩ := values m
      apply ih ⟨_, update_mem C s t m⟩
      intro x hx
      by_cases e : x = m
      · simp [e, ht]
      · simpa [e] using h x (by simp [e, hx])

theorem support_determines (g : C.State → Y) (s t : C.State)
    (h : C.Agree (C.support g) s t) : g s = g t := by
  classical
  suffices aux : ∀ D : Set C.M, D.Finite → (∀ m ∈ D, m ∉ C.support g) →
      ∀ s : C.State, (∀ m ∉ D, s.val m = t.val m) → g s = g t by
    exact aux _ (C.finiteDiff s t) (fun m hd hm => hd (h m hm)) s (fun _ hd => not_not.mp hd)
  intro D hd
  induction D, hd using Set.Finite.induction_on with
  | empty =>
      intro _ s he
      exact congrArg g (Subtype.ext (funext (fun m => he m (by simp))))
  | @insert m D _ _ ih =>
      intro avoids s he
      let v : C.State := ⟨_, update_mem C s t m⟩
      have eq : g s = g v := by
        by_contra hn
        exact avoids m (by simp) ⟨s, v, fun x hx => by simp [v, hx], hn⟩
      refine eq.trans (ih (fun x hx => avoids x (by simp [hx])) v ?_)
      intro x hx
      by_cases e : x = m
      · simp [v, e]
      · simpa [v, e] using he x (by simp [e, hx])

theorem support_subset_iff (g : C.State → Y) (I : Set C.M) :
    C.support g ⊆ I ↔ ∀ s t, C.Agree I s t → g s = g t := by
  constructor
  · exact fun h s t he => support_determines C g s t (fun x hx => he x (h hx))
  · rintro h m ⟨s, t, he, hn⟩
    by_contra hm
    exact hn (h s t (fun x hx => he x (fun e => hm (e ▸ hx))))

theorem inputRegion_subset_iff (f : C.State → C.State) (I : Set C.M) :
    C.inputRegion f ⊆ I ↔ ∀ s t, C.Agree I s t → C.Agree (C.outputRegion f) (f s) (f t) := by
  constructor
  · intro h s t he y hy
    apply support_determines C (fun v => (f v).val y) s t
    rintro m ⟨v, w, hv, hn⟩
    exact he m (h ⟨v, w, hv, y, hy, hn⟩)
  · rintro h m ⟨s, t, he, y, hy, hn⟩
    by_contra hm
    exact hn (h s t (fun x hx => he x (fun e => hm (e ▸ hx))) y hy)

end Silmaril.Proofs.Semantics.MaurerMachine
