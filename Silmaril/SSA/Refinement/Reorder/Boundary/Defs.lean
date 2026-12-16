module

public import Silmaril.SSA.Refinement.Reorder.Past.Thms
public import Silmaril.SSA.Refinement.NoFault.Examples.Thms

/-! Totality in Neel Krishnaswami's fork-past rule. Independent witness
using the SC token machine from *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Refinement.Reorder.Boundary

open Pool Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

/-- The child returns with no resources. The parent diverges. -/
noncomputable def early : Program :=
  Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩
    (fpK (Tree.ret PUnit.unit) (⊥ : Program) fun _ _ => Tree.ret PUnit.unit)

/-- Moving the local but divergent parent prefix first prevents the fork. -/
noncomputable def late : Program :=
  (⊥ : Program).bind fun x => Tree.node ⟨.inr .fork, (PUnit.unit, PUnit.unit)⟩
    (fpR (Tree.ret PUnit.unit) (fun _ _ => Tree.ret PUnit.unit) x)

end SSA.Refinement.Reorder.Boundary
