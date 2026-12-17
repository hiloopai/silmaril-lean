module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Defs

/-! Silmaril's decomposition of Neel Krishnaswami's extended outcomes. -/

@[expose] public section

universe u

namespace SSA.StandardClosedRuns

open Nom

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Fault-free agreement on exactly the observations of `Machine.outPlus`.
Exits compare nominal results, including the final world. -/
structure Agreement (M : Machine A S W) (c d : Tree S.R X) (w : W) : Prop where
  left : ¬ M.Faults c w
  right : ¬ M.Faults d w
  exitsTo : ∀ o, M.ExitsTo c w o ↔ M.ExitsTo d w o
  diverges : M.Diverges c w ↔ M.Diverges d w
  blocked : M.Blocked c w ↔ M.Blocked d w

end SSA.StandardClosedRuns
