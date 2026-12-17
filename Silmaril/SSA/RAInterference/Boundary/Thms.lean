module

public import Silmaril.SSA.RAInterference.Boundary.Defs
public import Silmaril.SSA.RAInterference.Abstract.Thms
import Silmaril.Proofs.SSA.RAInterference.Converse
import Silmaril.Proofs.SSA.RAInterference.Boundary

/-! A global separation of exact RA refinement from concrete trace inclusion. -/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence RARelease.Traces

/-- In uninterrupted runs an acquire can be repeated across a release
at a different key. No hypothesis on payloads or the continuation. -/
theorem reuse {n : ℕ} {V X : Type} {i j : Fin n} (ne : i ≠ j) (k : V → Prog n V X) :
    Matches (.get i fun y => .put j y (k y)) (.get i fun y => .put j y (.get i k)) :=
  Proofs.reuse ne k

namespace Boundary

/-- The hypothesis holds for every opening history, packing and frame
of the original model. -/
theorem refines : (raW ℕ Bool).Refines cache.tree reload.tree (compatible 2 Bool) :=
  refines_iff.mpr (reuse (by decide) Prog.ret)

/-- Key 0 advances across the interruption. The second read cannot
return false once the new timestamp has been published at key 1. -/
theorem separates : cache.concrete interrupted false ∧ ¬ reload.concrete interrupted false :=
  ⟨Proofs.cached, Proofs.excluded⟩

theorem not_included : ¬ Incl cache.concrete reload.concrete :=
  fun h => separates.2 (h _ _ separates.1)

/-- The very same interrupted trace occurs in the abstract specification. -/
theorem abstract_repair : reload.abstractDen interrupted false :=
  refines_abstract refines _ _ (.seed (placed_of_concrete separates.1).1 separates.1)

/-- Even both inclusions together cannot recover the exact final reader. -/
theorem converse_fails : Incl discard.concrete skip.concrete ∧
    Incl discard.abstractDen skip.abstractDen ∧
    ¬ (raW ℕ Bool).Refines discard.tree skip.tree (compatible 2 Bool) :=
  ⟨Proofs.converse.1, Proofs.converse.1.close, fun h => Proofs.converse.2 (refines_iff.mp h)⟩

end Boundary
end SSA.RAInterference
