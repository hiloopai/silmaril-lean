module

public import Silmaril.SSA.FreydAction.Center
public import Silmaril.SSA.FreydAction.Context
public import Silmaril.SSA.FreydAction.Indexed
public import Silmaril.SSA.FreydAction.Obstructions

/-!
# Action and symmetric premonoidal presentations of distributive Freyd categories

New Silmaril proofs of the comparison discussed by **Neel Krishnaswami** in
*ssa-v2*, `lean/SSA/Cat/Freyd.lean` and `notes/proofs.md` §1.3. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-freyd-action.md`.

Start with `SSA.FreydAction.representable_iff` for the exact conditions on
the chosen structure, `roundTrip_eq` for the action presentation and
`ofNativeRepresentation` for the coherent isomorphism over the value category.
-/
