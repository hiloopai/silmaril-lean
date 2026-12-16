module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolNoEff.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- (T4) (b) fails of the equality of pools of the standard model at each predicate. -/
theorem not_keepsEffAt_poolEq (π : Pred) : ¬ (poolEq 𝔸).KeepsEffAt (effSem 𝔸) π := by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  exact not_keepsEffAt_pool_acquire equivariantD16 noInventD16 Heap.w1 localActD16 (effSem 𝔸) π PUnit.unit
    (R := (⟨.emp, 0⟩ : Fml 𝔸)) (thr_precise _) (ℓ := ℓ) (p₀ := emp) (join_comm (join_emp _))

/-- **The equality of pools of the standard model does not keep the predicates of effects.** -/
theorem not_keepsEff_poolEq : ¬ (poolEq 𝔸).KeepsEff (effSem 𝔸) := fun hK =>
  not_keepsEffAt_poolEq .det (hK .det)

end SC.Std

end SSA.Interpreted
