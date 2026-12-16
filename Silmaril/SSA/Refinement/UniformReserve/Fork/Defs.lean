module

public import Silmaril.SSA.Refinement.UniformReserve.Standard.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms

/-!
# Fork and join an empty child

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {P : CAssn (thr A) Γ}
  {r : CTm (thr A) Γ ξ l .reg}

/-- The child's input and return formula each describe the empty part. -/
noncomputable abbrev nothing : FmlIn (thr A) Γ := BodyIn.emp.fml 0

/-- Return to the child exit without changing memory. -/
noncomputable def child : CTm (thr A) Γ ξ (.arr .unit) .reg := .app .stoup .unit

/-- Create a fresh child, join it and then execute the continuation. -/
noncomputable def forkSkip (r : CTm (thr A) Γ ξ l .reg) : CTm (thr A) Γ ξ l .reg :=
  .fork nothing nothing child (.join (.var .z) r.wk)

/-- Join first, then allow the continuation to refer to the fresh ID. -/
noncomputable def forkThen (r : CTm (thr A) (.base (thr A).tid :: Γ) ξ.c l .reg) :
    CTm (thr A) Γ ξ l .reg := .fork nothing nothing child (.join (.var .z) r)

end SSA.Designated.SC.Std.UniformReserve
