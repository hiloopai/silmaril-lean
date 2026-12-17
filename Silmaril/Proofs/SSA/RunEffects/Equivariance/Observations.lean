module

public import Silmaril.Proofs.SSA.RunEffects.Equivariance.Simulation

/-!
# All five observations with a renamed observer

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his run order at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs.Equivariance.Rename

variable {E G : Env A W F X} {π : FinPerm A} (r : Rename E G π)
  {D : Finset A} {σ τ : Cfg A S W F X} {q q' : E.Q}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include he hs

theorem ends (h : Ends M sem E D σ q τ q') :
    Ends M sem G (D.map π.toEmbedding) (π • σ) (r.point q) (π • τ) (r.point q') := by
  obtain ⟨empty, U, run⟩ := h
  exact ⟨by simp [empty], _, r.path he hs run⟩

theorem covers (h : Covers M sem E D σ q q') :
    Covers M sem G (D.map π.toEmbedding) (π • σ) (r.point q) (r.point q') := by
  obtain ⟨_, _, run⟩ := h
  exact ⟨_, _, r.path he hs run⟩

theorem divAt (h : DivAt M sem E D σ q q') :
    DivAt M sem G (D.map π.toEmbedding) (π • σ) (r.point q) (r.point q') := by
  obtain ⟨_, _, run, div⟩ := h
  exact ⟨_, _, r.path he hs run, (r.sim he hs).div (R := fun x y => y = r.state x) rfl div⟩

theorem infs (h : Infs M sem E D σ q) :
    Infs M sem G (D.map π.toEmbedding) (π • σ) (r.point q) :=
  (r.sim he hs).inf (R := fun x y => y = r.state x) rfl h

/-- The forward simulation takes the path. The inverse excludes
steps, moves and bottom at its endpoint. -/
theorem stuck (h : StuckAt M sem E D σ q q') :
    StuckAt M sem G (D.map π.toEmbedding) (π • σ) (r.point q) (r.point q') := by
  obtain ⟨U, τ, run, live, dead⟩ := h
  refine ⟨_, _, r.path he hs run, ?_, (r.inv.sim he hs).dead (r.inv_state (U, τ, q')).symm dead⟩
  simpa only [Cfg.smul_pool, FMap.smul_dom, ne_eq, Finset.map_eq_empty] using live

theorem pull (h : PoolLeR M sem G (D.map π.toEmbedding) (π • σ) (π • τ) (r.point q)) :
    PoolLeR M sem E D σ τ q := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v y x
    have ans := r.inv.ends he hs (h.le.ends _ _ (r.ends he hs x))
    simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using ans
  · intro y x
    have ans := r.inv.covers he hs (h.le.covers _ (r.covers he hs x))
    simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using ans
  · intro y x
    have ans := r.inv.divAt he hs (h.le.divAt _ (r.divAt he hs x))
    simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using ans
  · intro x
    have ans := r.inv.infs he hs (h.le.infs (r.infs he hs x))
    simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using ans
  · intro y x
    have ans := r.inv.stuck he hs (h.stuck _ (r.stuck he hs x))
    simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using ans

theorem order_iff : PoolLeR M sem G (D.map π.toEmbedding) (π • σ) (π • τ) (r.point q) ↔
    PoolLeR M sem E D σ τ q := by
  refine ⟨r.pull he hs, fun h => r.inv.pull he hs ?_⟩
  simpa only [inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply] using h

end Proofs.Equivariance.Rename

end SSA.Pool
