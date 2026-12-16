module

public import Silmaril.SSA.IndexedLambdaSSA.SCF.Defs

/-! # One test, no backedge, and the identity continuation -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.SCF

open Silmaril.SSA.IndexedLambdaSSA.SCF
open Silmaril.Isotope
open Silmaril.Isotope.Institution.Observational
open Silmaril.Isotope.Morphism
open Silmaril.MLIR.SCF.LetIter (RegionLoop)
open LetIter.LocallyNameless (Tm)

universe u v w

variable {Φ : Type u} {n : Nat}

variable (M : Model.{u,v,w} Φ n) (a : Tm Empty Φ n)

private theorem noStep (x y : RegionLoop.Entry M) : ¬ (wrap a).Backedge M x y := by
  rintro ⟨_, _, h, _⟩
  cases h

private theorem noFault (x : RegionLoop.Entry M) (t : M.σ) : ¬ (wrap a).LoopFaults M x t := by
  rintro ⟨_, _, h | ⟨_, _, h, _⟩⟩
  · cases h with | inl h => cases h
  · cases h

private theorem noDivergence (x : RegionLoop.Entry M) : ¬ (wrap a).LoopDiverges M x := by
  rintro ⟨R, hx, closed⟩
  rcases closed x hx with (h | ⟨_, _, h, _⟩) | ⟨y, h, _⟩
  · cases h.unfold with
    | core h => cases h with | inl h => cases h.unfold with | core h => cases h
  · cases h
  · exact noStep M a x y h

private theorem returns {v r : Value M.α} {s t : M.σ}
    (h : (wrap a).LoopReturns M (v, s) r t) : r = v ∧ t = s := by
  obtain ⟨_, path, test⟩ := h
  cases path with
  | tail _ step => exact (noStep M a _ _ step).elim
  | refl => cases test with | inl h => cases h; exact ⟨rfl, rfl⟩

theorem wrap_observe : (wrap a).observe M = iterBeh M a := by
  ext o
  cases o with
  | ret s v t =>
    constructor
    · rintro ⟨_, _, _, _, ha, h, k⟩
      obtain ⟨rfl, rfl⟩ := returns M a h
      cases k
      exact ha
    · intro h
      exact ⟨v, t, v, t, h, ⟨_, .refl, .inl .bv⟩, .bv⟩
  | fault s t =>
    constructor
    · rintro (h | ⟨_, _, _, h | ⟨_, _, _, h⟩⟩)
      · exact h
      · exact (noFault M a _ t h).elim
      · cases h
    · exact Or.inl
  | diverge s =>
    constructor
    · rintro (h | ⟨_, _, _, h | ⟨_, _, _, h⟩⟩)
      · exact h
      · exact (noDivergence M a _ h).elim
      · cases h.unfold with | core h => cases h
    · exact Or.inl

end Silmaril.Proofs.SSA.IndexedLambdaSSA.SCF
