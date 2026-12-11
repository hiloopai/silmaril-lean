module

public import Silmaril.Semantics.Domain.Parameterized.Iteration.Defs
public import Silmaril.Semantics.Domain.Parameterized.Indexed.Thms
public import Silmaril.Semantics.ElgotMonads.Thms

public section

namespace Silmaril.Proofs.Semantics.Domain.Parameterized.Iteration

open Silmaril.Semantics.Domain.Parameterized Silmaril.Semantics.Domain.Parameterized.Iteration

universe u
variable {X Y : Type u}

private theorem mem_lub {Z : Type*} {d : Set Z} {proj : Z → X → Set Y} {f : X → Set Y}
    (hf : IsLUB (proj '' d) f) {x : X} {y : Y} (hy : y ∈ f x) :
    ∃ z ∈ d, y ∈ proj z x := by
  have h : f ≤ fun a => {b | ∃ z ∈ d, b ∈ proj z a} := hf.2 (by
    rintro _ ⟨z, hz, rfl⟩ a b hb
    exact ⟨z, hz, hb⟩)
  exact h x hy

theorem scottContinuous_relBody : ScottContinuous (relBody (X := X) (Y := Y)) := by
  intro d _ hdir z hz
  obtain ⟨hf, hk⟩ := isLUB_prod.mp hz
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    exact relBody.monotone (hz.1 hw)
  · rintro g hg x y (hr | ⟨x', ht, hr⟩)
    · obtain ⟨w, hw, hy⟩ := mem_lub hf hr
      exact hg ⟨w, hw, rfl⟩ x (.inl hy)
    · obtain ⟨v, hv, hx'⟩ := mem_lub hf ht
      obtain ⟨w, hw, hy⟩ := mem_lub hk hr
      -- Both premises of the continuation rule hold at a common stage.
      obtain ⟨t, ht, hvt, hwt⟩ := hdir v hv w hw
      exact hg ⟨t, ht, rfl⟩ x (.inr ⟨x', hvt.1 x hx', hwt.2 x' hy⟩)

theorem results_partBody (f : X → Part (Y ⊕ X)) (k : X → Part Y) :
    results (partBody (f, k)) = relBody (results f, results k) := by
  funext x
  ext y
  change y ∈ (f x >>= Sum.elim Part.some k) ↔
    Sum.inl y ∈ f x ∨ ∃ x', Sum.inr x' ∈ f x ∧ y ∈ k x'
  simp [Part.mem_bind_iff, Sum.exists]

theorem mem_lfp_iff (f : X → Set (Y ⊕ X)) (x : X) (y : Y) :
    y ∈ lfp relBody f x ↔ Elgot.Nondet.Runs f x y := by
  constructor
  · have closed : relBody (f, fun x => {y | Elgot.Nondet.Runs f x y}) ≤
        fun x => {y | Elgot.Nondet.Runs f x y} := by
      rintro a b (hr | ⟨a', ht, hr⟩)
      · exact .done hr
      · exact .more ht hr
    exact fun hy => lfp_le relBody closed x hy
  · intro hr
    induction hr with
    | done hd => exact (lfp_unfold relBody f).le _ (.inl hd)
    | more ht _ ih => exact (lfp_unfold relBody f).le _ (.inr ⟨_, ht, ih⟩)

theorem fix_partBody_eq_iter (f : X → Part (Y ⊕ X)) : fix partBody f = Elgot.iter f := by
  apply le_antisymm (fix_le partBody (Elgot.Part.fixpoint f).ge)
  intro x y hy
  refine Elgot.Part.iter_induction f (fun a b => b ∈ fix partBody f a) ?_ ?_ hy
  · intro a b hb
    exact (fix_unfold partBody f).le a b (Part.mem_bind_iff.mpr ⟨.inl b, hb, Part.mem_some _⟩)
  · intro a a' b ht hb
    exact (fix_unfold partBody f).le a b (Part.mem_bind_iff.mpr ⟨.inr a', ht, hb⟩)

end Silmaril.Proofs.Semantics.Domain.Parameterized.Iteration
