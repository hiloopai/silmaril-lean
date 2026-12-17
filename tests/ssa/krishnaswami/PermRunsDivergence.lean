module

import Silmaril.SSA.KrishnaswamiPermRuns.Thms
import Silmaril.SSA.RunEffects.Equivariance.Thms
import Silmaril.SSA.Refinement.DeterministicPools.Sharpness.Thms
import Silmaril.SSA.Refinement.DivergentChoice.Thms

/-!
# A change of names preserves strict comparisons before divergence

Independent examples for **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.5(ii) and `EffRSmul.lean` at `26b65f27bbb41acd9277548fd81c824699bcaaa2`.
Reuse both existing separations. The token example uses the earlier reflection
rule. The heap example applies the author's forward rule to the inverse
permutation to reflect just the four observations.
-/

namespace SSA.Pool.PermRunsExample

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

section Token

open Machine.DetCounter

variable {A : Type u} [DecidableEq A] [Infinite A]

/-- On the token machine, releasing before divergence is a strict upper bound
for immediate divergence even though the upper tree satisfies the deterministic tag. -/
private theorem token (s : Finset A) (π : FinPerm A) :
    let p : Part A Machine.DetCounter.Tok PUnit := (.held, emp)
    let sem := fun _ : PUnit => (Set.univ : Set (Part A Machine.DetCounter.Tok PUnit))
    let b := Tree.thrF (𝔸 := A) (Fml := PUnit) freeBot
    let D := s.map π.toEmbedding
    LeRet (mach A) sem D ⊥ (π • b) (π • p) ∧
      ¬ LeRet (mach A) sem D (π • b) ⊥ (π • p) ∧
      UnitR (mach A) sem .det D (π • b) (π • p) := by
  intro p sem b D
  obtain ⟨det, _, le, ne⟩ := Refinement.DeterministicPools.strict_divergent s
  have he := (det_nb_false s s).1
  have hs (ρ : FinPerm A) (φ : PUnit) (r : Part A Machine.DetCounter.Tok PUnit) (_ : r ∈ sem φ) :
      ρ • r ∈ sem (ρ • φ) := Set.mem_univ _
  have bound : UnitR (mach A) sem .det s b p := by
    refine ⟨∅, freeBot, fun τ _ => smul_freeBot τ, det, ?_⟩
    rw [Finset.union_empty]
    exact LeR.refl le.valid'
  refine ⟨?_, ?_, SC.Pool.UnitR.smul he hs π bound⟩
  · simpa only [Tree.smul_bot] using SC.Pool.LeRet.smul he hs π le
  · intro rev
    apply ne
    apply (SC.Pool.LeRet.perm_iff he hs π).mp
    simpa only [Tree.smul_bot] using rev

end Token

section Heap

open Designated.SC.Std Refinement.DivergentChoice

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {w : Heap A} {D : Finset A} {a b : A}

/-- The choice releases one cell, the upper bound releases both. Moving the
addresses and heap together preserves even the four-clause separation. -/
private theorem heap (π : FinPerm A) (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b)
    (hw : supp w ⊆ D) (hs : ∀ (τ : FinPerm A) (φ : F) r, r ∈ sem φ → τ • r ∈ sem (τ • φ)) :
    let p : Part A (Heap A) F := (w, emp)
    let c := Tree.thrF (𝔸 := A) (Fml := F) (eitherCell a b)
    let d := Tree.thrF (𝔸 := A) (Fml := F) (bothCells a b)
    LeRet (model A).Mt sem (D.map π.toEmbedding) (π • c) (π • d) (π • p) ∧
      ¬ ShowsLeS (model A).Mt sem (fun _ => ∅) (D.map π.toEmbedding) (π • d) (π • c) (π • p) := by
  intro p c d
  obtain ⟨le, ne⟩ := Refinement.DivergentChoice.strict ha hb hne hw hs
  refine ⟨SC.Pool.LeRet.smul mt_equivariant hs π le, fun rev => ne ?_⟩
  have back := SC.Pool.ShowsLeS.smul (Sp := fun _ => ∅) (Sp' := fun _ => ∅)
    mt_equivariant hs π⁻¹ (fun _ _ h => h.elim) rev
  simpa only [FinPerm.map_map_inv, inv_smul_smul] using back

end Heap

end SSA.Pool.PermRunsExample
