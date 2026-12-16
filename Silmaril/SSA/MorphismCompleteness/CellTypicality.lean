module

public import Silmaril.SSA.MorphismCompleteness.CellInstances

import Silmaril.Proofs.SSA.MorphismCompleteness.CellTypicality

/-!
# The standard heap is not typical with variable points-to

New proofs for Neel Krishnaswami's C1, using the original
`Language.Typical` and the reserved-cell interpretation.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules

open _root_.SSA Nom Ref Std HeapTypicality
open AssertionCompleteness (realize)
open Entailments (probe jump Tag)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- I1 for every choice of standard pure value equations. -/
theorem values (H : LocalHeap N) (v : Tm sig .pure Γ A) :
    H.impl.model.val v = (model N).val v :=
  Proofs.values H v

/-- Any class containing both witnesses fails typicality for the
common precondition language, even if it also varies the data. -/
theorem not_typical_in {K : Type*} (V : K → Allocation.World) (i j : K)
    (hi : V i = (ordinary ℕ).world) (hj : V j = (alternative ℕ).world) :
    ¬ (language V).Typical i :=
  Proofs.not_typical_in V i j hi hj

/-- A more economical test needs only two pure jumps and a Boolean
input. Both terms admit independent total typings by `Entailments.typed`. -/
theorem tag_separation :
    let test := fun H : LocalHeap ℕ =>
      EqReg (.arr (Tag sig) .top .one) (realize H.impl.model (jump sig [] true))
        (realize H.impl.model (jump sig [] false)) (probe .top (covered H.world))
    test (ordinary ℕ) ∧ ¬ test (alternative ℕ) :=
  Proofs.tag_separation

/-- Removing the endpoint requirements changes I4. On a physical zero
the action succeeds, while observation of a logical cell faults. -/
theorem raw_read (l : Tm sig .pure Γ (.base .loc)) (γ : (Reserved.implementation N).model.env Γ) :
    let I := Reserved.implementation N
    let a := I.model.val l γ
    let w := Heap.single a (.num 0)
    I.machine.step ⟨SEOp.read, a⟩ w = some {Res.mk ∅ (Val.num 0, w)} ∧
      I.model.M.Faults (I.model.observe (.base .val) ((point I (reserved N) l.wk (.var .z)).fam γ)) w :=
  Proofs.raw_read l γ

/-- C1 typicality fails already over the local, fixed-data model class. -/
theorem not_typical : ¬ (language (LocalHeap.world (N := ℕ))).Typical (ordinary ℕ) :=
  not_typical_in LocalHeap.world (ordinary ℕ) (alternative ℕ) rfl rfl

end Silmaril.SSA.MorphismCompleteness.CellRules
