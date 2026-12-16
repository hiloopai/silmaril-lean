module

public import Silmaril.Proofs.SSA.Refinement.Uniform.LoopSteps

/-!
# Every covered endpoint permits autonomous divergence

Adapts the Silmaril `LocalPoolUniformity` argument to the designated machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {E : Tester} {s u : States E} {b : Bool} {t k : ℤ} {i : ℕ}
  {v : Rank ⊕ ℤ} {p z : Share}

private def Enabled (b : Bool) (t : ℤ) (s : States E) : Prop :=
  ∃ i, Live b s.2.1 t i ∧ Fits sem s.2.1 (E.part s.2.2)

private theorem enabledReach (h : Enabled b t s) (hr : (system E).Reach s u) : Enabled b t u := by
  induction hr with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨i, h, _, hf⟩ := ih
    rcases hs with hs | ⟨_, hm⟩
    · obtain ⟨_, _, h', hf', _⟩ := h.step hf hs
      exact ⟨_, h', _, hf'⟩
    · cases hm with
      | mk _ _ hm hF _ => exact ⟨i, h.ofPool hm.pool_eq, hF⟩

theorem divergesAtCovered {D T o q q'} (he : p.1 = writer i)
    (hf : Fits sem (Cfg.one T t (loop b k) p o) (E.part q))
    (hc : Covers machine sem E D (Cfg.one T t (loop b k) p o) q q') :
    DivAt machine sem E D (Cfg.one T t (loop b k) p o) q q' := by
  obtain ⟨_, _, hr⟩ := hc
  refine ⟨_, _, hr, Enabled b t, enabledReach ⟨_, .ready Active.one he, hf⟩ hr, ?_⟩
  rintro s ⟨i, h, _, hf⟩
  cases h with
  | ready h hp =>
    obtain ⟨_, _, _, _, hs, _, h', hp', hf', _⟩ := possibleIssue h hp hf (v := .inl .leaf) trivial
    exact .inr ⟨_, hs, _, .pending h' hp', _, hf'⟩
  | pending h hp =>
    obtain ⟨_, _, _, hs, _, h', hp', hf', _⟩ := possiblePark h hp hf
    exact .inr ⟨_, hs, _, .ready h' hp', _, hf'⟩

end Proofs

end SSA.Refinement.Uniform
