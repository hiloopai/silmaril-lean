module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-! A share at the other key survives a change of lock status. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)} {ℓ m : A} {p a b : Part A W F} {cl cm : LCell F}

/-- Subshares of a lock cell only depend on the entry at its key. -/
private theorem keep {p' : Part A W F} (eq : p'.2.2.1.val ℓ = p.2.2.1.val ℓ)
    (h : Sub (cell W ℓ cl) p) : Sub (cell W ℓ cl) p' := by
  obtain ⟨c, key, same | ⟨_, j⟩⟩ := cell_sub h
  · exact same ▸ Sub.of_join_right (join_cell_erase (eq.trans key))
  · exact (Sub.of_join_right (Pool.join_cell j)).trans
      (Sub.of_join_right (join_cell_erase (eq.trans key)))

/-- No disjointness assumption on the frames. The two keys must differ. -/
theorem acqThen (ne : ℓ ≠ m) (l : cl.held = false) (jl : Join a (cell W ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell W m cm) p) : AcqThen sem ℓ m p := by
  refine ⟨cl, a, l, jl, ?_⟩
  intro _ _ y _ h h'
  have eq := (join_cell_val_of_ne h ne.symm).trans (join_cell_val_of_ne jl ne.symm).symm
  obtain ⟨f, hf⟩ := (keep eq (Sub.of_join_right jm)).trans (Sub.of_join_left h')
  exact ⟨cm, f, k, hf⟩

end SSA.Refinement.OpenLock.Whole.Proofs
