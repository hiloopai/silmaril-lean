module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqPoolRNoEff.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolNoEff.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- (T4) (b) fails of the equality of pools of the standard model at each predicate. -/
theorem not_keepsEffAt_poolEq (π : Pred) : ¬ (poolEq 𝔸).KeepsEffAt (effSem 𝔸) π := by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  exact not_keepsEffAt_poolR_acquire equivariantD16 noInventD16 Heap.w1 localActD16 (effSem 𝔸) π PUnit.unit
    (R := (⟨.emp, 0⟩ : _root_.SSA.Std.Fml 𝔸)) (thr_precise _) (ℓ := ℓ) (p₀ := emp) (join_comm (join_emp _))

/-- **The equality of pools of the standard model does not keep the predicates of effects.** -/
theorem not_keepsEff_poolEq : ¬ (poolEq 𝔸).KeepsEff (effSem 𝔸) := fun hK =>
  not_keepsEffAt_poolEq .det (hK .det)

end SC.Std

end SSA.RunOrder
