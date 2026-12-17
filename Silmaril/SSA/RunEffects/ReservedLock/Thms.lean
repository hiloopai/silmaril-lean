module

public import Silmaril.SSA.RunEffects.EffectRules.Thms
public import Silmaril.SSA.RunEffects.Heap.Thms
import Silmaril.Proofs.SSA.RunEffects.ReservedLock

/-! Acquisition of Neel Krishnaswami’s standard heap lock under the
two effect clauses of `notes/concurrent/invariant-safety.md` §7.1. -/

public noncomputable section

namespace SSA.RunEffects.Reserved.Example

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open RunEffects.Example Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (x : ℚ) (hx : 0 < x) (hu : x ≤ 1)

/-- All legal shares meet the held-resource post. -/
theorem typed : Reg .part (after (A := A) x hx hu) takeLock (before x hx hu) (acquireFx x) :=
  Reg.of_fixed (RunEffects.Example.typed x hx hu)

theorem nb_iff :
    Reg .part (after (A := A) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 :=
  (Reg.fixed_iff (.inr id)).trans (RunEffects.Example.nb_iff x hx hu)

/-- Even with extra names, no tag can be justified on a proper share. -/
theorem share_iff (lt : x < 1) (δ : Fx) :
    Reg .part (after (A := A) x hx hu) takeLock (before x hx hu) δ ↔ ∀ π, ¬ δ.has π :=
  ⟨fun h _ tag => Proofs.no_tag x hx hu lt tag h.2,
    fun h => Reg.of_fixed ((RunEffects.Example.share_iff x hx hu lt δ).mpr h)⟩

end SSA.RunEffects.Reserved.Example
