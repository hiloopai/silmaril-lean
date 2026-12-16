module

public import Silmaril.SSA.Refinement.PoolSwitch.Thms
public import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Defs
public import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms

/-!
# The two-share counterexample in the designated standard model

Transport of Silmaril's typed witness for Neel Krishnaswami's G4.
See `NOTICES/KrishnaswamiSSA` and `notes/concurrent/refinement.md` §§4.3, 4.14.
-/

@[expose] public section
noncomputable section

namespace SSA.Designated.Ref.PoolSwitch.TwoLocks

open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC
open SC.Std (model thr)
open SSA.Interpreted.Ref.ThreadAxioms

/-- Two lock variables in the order of the interpreted example. -/
abbrev vars := Halves.vars

/-- Acquire the newer variable first. -/
def left : CTm (thr ℕ) vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.acquire (.var (.s .z)) (.app .stoup .unit))

/-- Acquire the older variable first. -/
def right : CTm (thr ℕ) vars (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var (.s .z)) (.acquire (.var .z) (.app .stoup .unit))

/-- Reuse the distinct-lock precondition and both half shares, including equivariance. -/
def pre : CAssn (thr ℕ) vars := ⟨Halves.pre.sat, Halves.pre.smul_mem⟩

/-- Partial correctness with no resource requirement at a unit exit. -/
def post : LTyR (thr ℕ).parts vars (.arr .unit) := .arr .unit .top Fx.one

end SSA.Designated.Ref.PoolSwitch.TwoLocks
