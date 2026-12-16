module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqPoolRNoEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRNoEff.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- (T4) (b) fails of the equality of pools on runs of the standard model at each predicate. -/
theorem not_keepsEffAt_poolEqR (π : Pred) : ¬ (poolEqR 𝔸).KeepsEffAt (effSem 𝔸) π := by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  exact not_keepsEffAt_poolR_acquire equivariantD16 noInventD16 Heap.w1 localActD16 (effSem 𝔸) π PUnit.unit
    (R := (⟨.emp, 0⟩ : Fml 𝔸)) (thr_precise _) (ℓ := ℓ) (p₀ := emp) (join_comm (join_emp _))

/-- **The equality of pools on runs of the standard model does not keep the predicates of
effects.** -/
theorem not_keepsEff_poolEqR : ¬ (poolEqR 𝔸).KeepsEff (effSem 𝔸) := fun hK =>
  not_keepsEffAt_poolEqR .det (hK .det)

end SC.Std

end SSA.Designated
