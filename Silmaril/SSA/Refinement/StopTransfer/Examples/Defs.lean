module

public import Silmaril.SSA.Refinement.NoFault.Examples.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, invariant-safety §§4, 5, (R-s) after (O2).
New Silmaril example using his newlock–destroy law. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Examples

open Pool SepAlg Nom Machine.DetCounter Observations.Examples NoFault.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

/-- The only formula accepts the empty part. This indexed stop post also
requires that at least three names have become known. -/
def counted (D : Finset ℕ) : Set (Part ℕ World PUnit) :=
  {r | 3 ≤ D.card ∧ r = emp}

/-- Create and destroy an empty lock immediately before the principal stops. -/
noncomputable def delayed : Program :=
  newlockN PUnit.unit fun ℓ => destroyN ℓ deposit

end SSA.Refinement.StopTransfer.Examples
