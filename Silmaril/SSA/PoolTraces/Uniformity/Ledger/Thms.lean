module

public import Silmaril.SSA.PoolTraces.Uniformity.Ledger.Defs
import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Ledger

/-! The closure properties needed to form the resource algebra. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg

/-- An exclusive cell persists unchanged in the whole. -/
theorem extendsMap {h g w : Ledger} (hj : Join h g w)
    {a b} (he : h.val a = some b) : w.val a = some b :=
  Proofs.extendsMap hj he

/-- Permutations preserve compatibility. -/
theorem validSmul (π : FinPerm ℤ) {w : Ledger} (hw : Valid w) : Valid (π • w) :=
  Proofs.validSmul π hw

/-- A single cell always forms a valid resource. -/
theorem validSingle (a : ℤ) (v : Credit) : Valid (FMap.single a ⟨v⟩) :=
  Proofs.validSingle a v

end SSA.Pool.PoolTraces.Uniformity
