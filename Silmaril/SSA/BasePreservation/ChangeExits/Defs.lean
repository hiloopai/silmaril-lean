module

public import Silmaril.SSA.BasePreservation.Abstraction.Thms
public import Silmaril.SSA.RecordSaturation.Thms

/-! # Testing base equations with permissive exits

New S2 and S7 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ChangeExits
open Ref SSA.Std Escape BaseStructure RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Saturate a single-location replacement comparison. All exits accept any
argument and heap. Any heap extending the fresh caller input is admitted. -/
def test (s : Site N) : Site.J N :=
  .eqReg (exits (model N) (Addr :: s.Γ) s.l) (RTm.slet (.lam s.r) s.c).wk
    (Standard.statement s.P s.Q s.r).wk (((s.P.star s.F).wk.and Assn.fresh).star .top)

end SSA.BasePreservation.ChangeExits
