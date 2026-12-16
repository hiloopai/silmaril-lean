module

public import Silmaril.SSA.Krishnaswami.Thread.SegNames.Thms

/-!
# All-runs nonblocking for Neel Krishnaswami's concurrent SSA

New segment predicate for T1′ of *ssa-v2*, notes/concurrent. At every node
reachable on the owned part, the action must be safe there and have no
blocking extension. Persistence transports this requirement across changes
of frame. Divergence, including the bottom tree, is allowed.
-/

@[expose] public section

universe u

namespace SSA.ClosedPoolSafety

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- Fault on the part, or empty outcomes in some compatible frame. -/
def obstruction (M : Machine 𝔸 S W) (a : S.Act) (h : W) : Prop :=
  M.step a h = none ∨ ∃ g w, Join h g w ∧ M.step a w = some ∅

/-- No finite prefix of the segment reaches an obstruction. -/
def mustNb (M : Machine 𝔸 S W) : M.SegPred :=
  fun _ _ _ c h => ¬ M.Halts (obstruction M) c h

end SSA.ClosedPoolSafety
