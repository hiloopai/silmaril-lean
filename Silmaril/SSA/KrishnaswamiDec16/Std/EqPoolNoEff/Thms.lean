module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolNoEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# At the standard model the equality of pools does not keep the predicates of effects
(notes/concurrent/theorems.md (T4), (T2))

The equality of pools does not keep the predicates of effects (`EqSem.KeepsEff`), so (T2) for a
derivation with `eq-effect` is not by the laws for pools alone: it goes by equality at a type
(`Std.CEq.sound_std_inner`, `Conc/EqTEqSound.lean`).  It keeps none of the three
(`Ref.not_keepsEffAt_pool_acquire`): the formula `emp` is precise, the cell of a lock with it is a
part, and `acquire ℓ; release ℓ; ret ()` is equal as a pool to `ret ()` at that part and has no
predicate.  At `ro` and `det` also `let ℓ = newlock[emp]; destroy ℓ; ret ()` is equal as a pool to
`ret ()`, at the part `emp`, and has `nb` only (`Ref.not_keepsEffAt_pool`).

* `not_keepsEffAt_poolEq`: (T4) (b) fails of `poolEq 𝔸` at each predicate.
* `not_keepsEff_poolEq`: so it fails of `poolEq 𝔸`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- (T4) (b) fails of the equality of pools of the standard model at each predicate. -/
theorem not_keepsEffAt_poolEq (π : Pred) : ¬ (poolEqD16 𝔸).KeepsEffAt (effSemD16 𝔸) π := by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  exact not_keepsEffAt_pool_acquire equivariantD16 noInventD16 Heap.w1 localActD16 (effSemD16 𝔸) π PUnit.unit
    (R := (⟨.emp, 0⟩ : Fml 𝔸)) (thr_preciseD16 _) (ℓ := ℓ) (p₀ := emp) (join_comm (join_emp _))

/-- **The equality of pools of the standard model does not keep the predicates of effects.** -/
theorem not_keepsEff_poolEq : ¬ (poolEqD16 𝔸).KeepsEff (effSemD16 𝔸) := fun hK =>
  not_keepsEffAt_poolEq .det (hK .det)

end Std

end SSA
