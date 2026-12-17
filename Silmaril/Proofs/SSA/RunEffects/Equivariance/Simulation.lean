module

public import Silmaril.Proofs.SSA.RunEffects.Equivariance.Names

/-!
# Simulating pool steps and observer moves in both directions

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

namespace Proofs.Equivariance

/-- The same observer in two coordinate systems. -/
structure Rename (E G : Env A W F X) (π : FinPerm A) where
  point : E.Q ≃ G.Q
  part : ∀ q, G.part (point q) = π • E.part q
  move : ∀ q B N l bit q', G.move (point q) (B.map π.toEmbedding) (N.map π.toEmbedding)
    (π • l) bit (point q') ↔ E.move q B N l bit q'

@[expose] def rename (E : Env A W F X) [MulAction (FinPerm A) E.Q] (π : FinPerm A) :
    Rename E (E.permuted π) π where
  point := MulAction.toPerm π
  part q := by change π • E.part (π⁻¹ • π • q) = _; rw [inv_smul_smul]
  move q B N l bit q' := by
    change E.move (π⁻¹ • π • q) _ _ (π⁻¹ • π • l) bit (π⁻¹ • π • q') ↔ _
    simp only [FinPerm.map_map_inv, inv_smul_smul]

namespace Rename

variable {E G : Env A W F X} {π : FinPerm A} (r : Rename E G π)

@[expose] def inv : Rename G E π⁻¹ where
  point := r.point.symm
  part q := by
    have h := r.part (r.point.symm q)
    rw [Equiv.apply_symm_apply] at h
    rw [h, inv_smul_smul]
  move q B N l bit q' := by
    rw [← r.move, Equiv.apply_symm_apply, Equiv.apply_symm_apply, FinPerm.map_inv_map,
      FinPerm.map_inv_map, smul_inv_smul]

abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

@[expose] def state (x : State S E) : State S G :=
  (x.1.map π.toEmbedding, π • x.2.1, r.point x.2.2)

omit [Infinite A] in
theorem inv_state (x : State S E) : r.inv.state (r.state x) = x := by
  simp only [state, inv, FinPerm.map_map_inv, inv_smul_smul, Equiv.symm_apply_apply]

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  {s t : State S E}

include he hs in
/-- Adapt Krishnaswami's `EStep.smul` to two observers. -/
theorem step (h : (sys M sem E).step s t) : (sys M sem G).step (r.state s) (r.state t) := by
  cases h with
  | @mk D σ σ' q i B N z hf act fresh =>
    have fit := hf.smul hs π
    have take := act.smul he hs π
    rw [← r.part] at fit take
    have dis : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).mpr fresh
    simp only [state, Finset.map_union, map_supp]
    exact EStep.mk fit take dis

include hs in
/-- Adapt `EMove.smul`. Both marked and unmarked moves keep their exact bit. -/
theorem take {b : Bool} (h : (sys M sem E).move s b t) :
    (sys M sem G).move (r.state s) b (r.state t) := by
  cases h with
  | @mk D σ σ' q q' B N l z hf mv act next fresh =>
    have fit := hf.smul hs π
    have changePool := act.smul hs π
    have after := next.smul hs π
    rw [← r.part] at fit changePool after
    rw [← r.part] at changePool
    have dis : Disjoint (B.map π.toEmbedding) (D.map π.toEmbedding ∪ supp (π • z).1) := by
      rw [show (π • z).1 = π • z.1 from rfl, ← map_supp, ← Finset.map_union]
      exact (Finset.disjoint_map _).mpr fresh
    simp only [state, Finset.map_union, map_supp]
    exact EMove.mk fit ((r.move ..).mpr mv) changePool after dis

include he hs in
theorem sim : Sys.Sim (sys M sem E) (sys M sem G) (fun x y => y = r.state x) where
  step _ _ _ eq h := by subst eq; exact ⟨_, r.step he hs h, rfl⟩
  move _ _ b _ eq h := by subst eq; exact ⟨b, _, r.take hs h, id, rfl⟩
  bot _ _ eq h := by
    subst eq
    obtain ⟨t, p, ht⟩ := h
    exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
      (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

include he hs in
theorem path (h : (sys M sem E).Reach s t) :
    (sys M sem G).Reach (r.state s) (r.state t) := by
  obtain ⟨_, run, rfl⟩ := (r.sim he hs).reach (R := fun x y => y = r.state x) rfl h
  exact run

end Rename

end Proofs.Equivariance

end SSA.Pool
