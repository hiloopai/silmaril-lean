module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Thms

/-! # A live comparison with a strictly partial representative

Independent example for **Neel Krishnaswami**'s *ssa-v2* base rules.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.Visibility.Example
open Ref SSA.Std BaseStructure.Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The stronger exit for the earlier location inhale. -/
def restricted : LTyR (model N) [Addr] (.arr Addr) :=
  .arr Addr (freshExit ((returnedName N []).substS (Subst.ofRen Ren.wk).lift.lift)) .one

/-- Acquire and release a scratch cell before generating the actual return address.
The intervening identity binding separates generation from acquisition. -/
def separated : RTm (model N) [Addr] (.arr Addr) .reg :=
  let cell : Assn (model N) [.unit, Addr, Addr] := (pt (.var .z) (numT 0)).wk
  let r := RTm.new (temporary N [Addr])
  .new (.slet .stoup (.inhale .unit cell (.exhale .unit cell.wk r.wk.wk.wk)))

end SSA.BasePreservation.Visibility.Example
