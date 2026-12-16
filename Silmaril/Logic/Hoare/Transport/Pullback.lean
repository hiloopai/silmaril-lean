module

public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms
public import Silmaril.Logic.Hoare.Transport.Rules
public import Mathlib.Data.Set.Lattice.Image

/-! # State projections and universal quantification over their fibers -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Typed

variable {P Q : Program} (M : Pointwise P) (N : Pointwise Q)

/-- Translate initial predicates by inverse image. The postcondition
can have a different shape, e.g. predicates on a dependent exit sort. -/
def pullback (input : P.Input → Q.Input) (output : P.Output → Q.Output)
    (code : ∀ {i o}, P.Code i o → Q.Code (input i) (output o))
    (project : ∀ {i}, N.State (input i) → M.State i)
    (post : ∀ {i o}, M.Post i o → N.Post (input i) (output o))
    (mono : ∀ {i o}, Monotone (@post i o)) : Translation M.logic N.logic where
  input := input
  output := output
  code := code
  pre p := project ⁻¹' p
  post := post
  pre_mono := fun h => Set.preimage_mono h
  post_mono := fun h => mono h

variable {M N} {i : P.Input} {o : P.Output}

/-- Reflection on all source predicates determines the source predicate by
universal, not existential, quantification over implementations. -/
theorem preimage_tests_iff {A B : Type*} (π : B → A) (s : Set A) (t : Set B) :
    (∀ p, π ⁻¹' p ⊆ t ↔ p ⊆ s) ↔ s = Set.kernImage π t :=
  ⟨fun h => le_antisymm (Set.subset_kernImage_iff.mpr ((h s).mpr le_rfl))
      ((h _).mp (Set.subset_kernImage_iff.mp le_rfl)),
    fun e _ => e.symm ▸ Set.subset_kernImage_iff.symm⟩

variable (f : Translation M.logic N.logic) (π : N.State (f.input i) → M.State i)
  (hp : ∀ p, f.pre p = π ⁻¹' p) (c : P.Code i o) (q : M.Post i o)
include hp

/-- No surjectivity assumption. An empty fiber satisfies the universal test. -/
theorem partial_pullback_iff :
    (∀ p, PartialCorrectness N.logic (f.pre p) (f.code c) (f.post q) ↔
      PartialCorrectness M.logic p c q) ↔
    wlp M.logic c q = Set.kernImage π (wlp N.logic (f.code c) (f.post q)) := by
  simp only [partial_iff_le_wlp, hp]
  exact preimage_tests_iff π _ _

theorem total_pullback_iff :
    (∀ p, TotalCorrectness N.logic (f.pre p) (f.code c) (f.post q) ↔
      TotalCorrectness M.logic p c q) ↔
    wp M.logic c q = Set.kernImage π (wp N.logic (f.code c) (f.post q)) := by
  simp only [total_iff_le_wp, hp]
  exact preimage_tests_iff π _ _

end Silmaril.Logic.Hoare.Transport
