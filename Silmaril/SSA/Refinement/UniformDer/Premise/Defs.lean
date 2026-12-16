module

public import Silmaril.SSA.Refinement.Uniform.Labels.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqSound.Thms

/-!
# The closed square in the released derivation system

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.UniformDer

open Nom Pool
open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

open Uniform Uniform.Labels
open scoped PoolTraces.Uniformity

/-- The same closed label equation as in the pool counterexample, at either flag. -/
noncomputable abbrev premise : Designated.Ref.CEqJ thr := .lab (.prod K K) roundL roundR M

noncomputable abbrev inner := Designated.SC.EqSem.ofTEq thr equivariant noInvent w1

/-- The fixed built-in laws remain. Supply no additional region equations. -/
def noExtra : Designated.Ref.CAx thr := fun _ _ _ _ => False

end SSA.Refinement.UniformDer
