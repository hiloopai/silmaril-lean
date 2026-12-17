module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Defs
public import Silmaril.SSA.BasePreservation.InlineModel.Defs

/-! # The allocation expansion of the inline producer

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence.Inline
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits ObservedBlock.Example
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
local notation "Md" => model N
local notation "E" => HeapTypicality.effects N
local notation "Done" => LTyR.arr (I := model N) Ty.unit Assn.top Fx.one

/-- Observe the old key, then free it inline. -/
def observed (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    RTm (model N) (Addr :: Params) (.arr .unit) .reg :=
  .observe Addr (footprint N k) (dispose N (Addr :: Params))

/-- One particular typed allocation expansion, after adding an unused address. -/
def instanceEq (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : Site.J N :=
  .eqReg (.arr .unit .top .one) (inlined N k).c.wk
    (expand (numT k) ((observed N k).ren (Ren.wk (A := Addr)).lift)) (input N).wk

end SSA.BasePreservation.AllocationCongruence.Inline
