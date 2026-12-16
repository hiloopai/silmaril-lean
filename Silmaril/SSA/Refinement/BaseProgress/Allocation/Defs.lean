module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.ImplementationMaps.Computations.Thms

/-!
# Repeated allocation on the standard heap

Independent example for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.4, 4.8. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.BaseProgress

/-- Allocate a cell initialized to `v`, ignore its address and repeat.
Each round uses the standard heap instruction. -/
noncomputable def allocLoop {A : Type} [DecidableEq A] [Infinite A] (v : Val A) :
    Tree (Std.asig A).R PUnit :=
  Ref.ImplementationMaps.repeatAction (⟨Std.SEOp.alloc, v⟩ : (Std.asig A).Act)

end SSA.Refinement.BaseProgress
