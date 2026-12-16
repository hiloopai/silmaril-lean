module

public import Silmaril.SSA.Refinement.UniformReserve.Index.Thms
public import Silmaril.SSA.Refinement.UniformReserve.Orbit.Thms
public import Silmaril.SSA.Refinement.UniformDer.Standard.Thms

/-!
# Fixed standard-heap derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- The standard specifications, effects and heap equations. The only
excluded rule is unrestricted uniformity at the outer flag. -/
noncomputable abbrev Fixed (A : Type) [DecidableEq A] [Infinite A] :=
  CDerOn (specs A) (eff A) (ax A) Rules

end SSA.Designated.SC.Std.UniformReserve
