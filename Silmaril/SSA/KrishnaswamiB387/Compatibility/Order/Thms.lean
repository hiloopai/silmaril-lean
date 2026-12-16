module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.Compatibility.Order

/-!
# Partial order of message views

Silmaril adds transitivity and antisymmetry to Neel Krishnaswami's reflexivity
results in `lean/SSA/RA/ViewUpStd.lean`. No additional order instance is installed.
-/

public section

namespace SSA.RAV

variable {𝔸 : Type} {h i j : Hist 𝔸} {m n p : Mem 𝔸}

/-- Message views can grow in stages without changing timestamps or values. -/
theorem Hist.Le.trans (hi : h.Le i) (ij : i.Le j) : h.Le j :=
  B387Proofs.histTrans hi ij

/-- Two-way comparison recovers all entries of a history. -/
theorem Hist.Le.antisymm (hi : h.Le i) (ih : i.Le h) : h = i :=
  B387Proofs.histAntisymm hi ih

/-- Transitivity for the pointwise memory order. -/
theorem MLe.trans (mn : MLe m n) (np : MLe n p) : MLe m p :=
  B387Proofs.memTrans mn np

/-- Two-way comparison recovers the memory itself, including all message views. -/
theorem MLe.antisymm (mn : MLe m n) (nm : MLe n m) : m = n :=
  B387Proofs.memAntisymm mn nm

end SSA.RAV
