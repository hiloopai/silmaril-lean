module

public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.PoolTraces.Uniformity.Revised.Thms

/-! Instantiate Neel Krishnaswami's uniformity assumptions on the
Silmaril counterexample and check both orientations of refinement. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

theorem proof_hypothesesRev :
    UnifHypRev machine sem (Machine.namesPost (entries _)) (Machine.namesPost (entries _))
      {0} linked ranked forgetKey where
  hW := w1
  hM := persistent
  hE := equivariant
  hI := noInvent
  hsem := equivSem
  hJ := fun _ _ h => entriesMono _ h
  hJ' := fun _ _ h => entriesMono _ h
  hcs := linkedSupported
  hcs' := rankedSupported
  hτs := forgetSupported _
  hc := fun _ _ _ hd hx hm =>
    safety_iff.2 (linkedSafe (Finset.singleton_subset_iff.1 hd) hx hm)
  hc' := fun _ _ _ hd _ hm =>
    safety_iff.2 (rankedSafe (Finset.singleton_subset_iff.1 hd) hm)
  hτJ := fun _ _ _ h => forgetEntry h

end SSA.Pool.PoolTraces.Uniformity
