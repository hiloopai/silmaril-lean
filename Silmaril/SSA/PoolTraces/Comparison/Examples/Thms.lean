module

public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.PoolTraces.Uniformity.Revised.Thms
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Examples

/-! Neel Krishnaswami's positive results determine which observations
agree in the Silmaril example of name loss. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

/-- The two loop bodies satisfy every field of the revised uniformity hypotheses. -/
theorem hypothesesRev :
    UnifHypRev machine sem (Machine.namesPost (entries _)) (Machine.namesPost (entries _))
      {0} linked ranked forgetKey :=
  proof_hypothesesRev

theorem hypotheses :
    UnifHyp machine sem (Machine.namesPost (entries _)) (Machine.namesPost (entries _))
      {0} linked ranked forgetKey :=
  hypothesesRev.toPinned

/-- No finite set of parameters suffices on this invariant. -/
theorem notKeepsNames (sd : Finset ℤ) : ¬ KeepsNames sd (entries _) forgetKey := by
  obtain ⟨x, p, he, hn⟩ := dropsNames sd
  exact fun h => hn (h x p he)

variable {D : Finset ℤ} {x : ℕ × ℤ} {p : Share}

/-- Both finite observations agree at every entry. -/
theorem finiteAgreement (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked (forgetKey x)) p ∧
      ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger ranked (forgetKey x)) (Tree.dagger linked x) p :=
  showsFin_unif_equiv hypotheses (fun _ _ _ h ha hp => square (Finset.singleton_subset_iff.1 h) ha hp)
    (Finset.singleton_subset_iff.2 h0) hx hm

/-- All four observations of the mapped loop are included in those of the original. -/
theorem reverseLe (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Le machine sem D (Tree.dagger ranked (forgetKey x)) (Tree.dagger linked x) p :=
  Le.unif' hypotheses (fun _ _ _ h ha hp => (square (Finset.singleton_subset_iff.1 h) ha hp).2)
    (Finset.singleton_subset_iff.2 h0) hx hm

/-- At the initial entry refinement is strict, also with revised safety. -/
theorem strictRev :
    Pool.LeRev machine sem {0} (Tree.dagger ranked 0) (Tree.dagger linked (0, 0)) emp ∧
      ¬ Pool.LeRev machine sem {0} (Tree.dagger linked (0, 0)) (Tree.dagger ranked 0) emp :=
  ⟨le_iff.2 (reverseLe (Finset.mem_singleton_self _) initialEntry.2 initialEntry.1), notLeRev⟩

end SSA.Pool.PoolTraces.Uniformity
