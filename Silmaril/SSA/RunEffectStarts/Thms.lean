module

public import Silmaril.SSA.RunEffectStarts.Defs
import Silmaril.Proofs.SSA.RunEffectStarts.Heap

/-! A standard heap assertion for **Neel Krishnaswami**'s fitting-start
question at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`,
`notes/concurrent/invariant-safety.md` §7.10 (L1). -/

public section

namespace SSA.RunEffects.Starts

open Nom Pool SepAlg Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- A fitting start exists exactly when the protected address is not already owned. -/
theorem heap_start_iff (D : Finset A) (h : Heap A) (ℓ b : A) :
    HasStart (model A).sig X (thr A).sem D (withLock h ℓ (protectedCell b)) ↔ b ∉ h.dom :=
  Proofs.heap_start_iff D h ℓ b

/-- Both the assertion and its lock invariant have inhabitants even when
the two addresses are equal. -/
theorem ownsWithLock_nonempty (ℓ a b : A) :
    ((ownsWithLock (A := A)).assn.sat (((PUnit.unit, b), a), ℓ)).Nonempty ∧
      ((thr A).sem (protectedCell b)).Nonempty :=
  Proofs.ownsWithLock_nonempty ℓ a b

/-- At every member of this standard assertion the only obstruction
to starting is aliasing of the two heap addresses. -/
theorem assertion_start_iff (D : Finset A) {ℓ a b : A} {q : LPart A (Heap A) (thr A).Fml}
    (hq : q ∈ (ownsWithLock (A := A)).assn.sat (((PUnit.unit, b), a), ℓ)) :
    HasStart (model A).sig X (thr A).sem D q.1 ↔ a ≠ b :=
  Proofs.assertion_start_iff D hq

/-- Assertion membership alone does not ensure a fitting start, even
with an inhabited, precise lock invariant in the standard model. -/
theorem aliased_no_start (ℓ a : A) (D : Finset A) :
    ∃ q ∈ (ownsWithLock (A := A)).assn.sat (((PUnit.unit, a), a), ℓ),
      ¬ HasStart (model A).sig X (thr A).sem D q.1 := by
  obtain ⟨q, hq⟩ := (ownsWithLock_nonempty ℓ a a).1
  exact ⟨q, hq, fun hs => (assertion_start_iff D hq).mp hs rfl⟩

end SSA.RunEffects.Starts
