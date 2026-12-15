module

public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
public import Silmaril.SSA.Krishnaswami.Par.ChInter.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChRace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `race` and `;;` up to the choices of the scheduler (lab-assertions-par.md 10.10)

* `Reach.of_race`, `Head.of_race`, `head_race_end` to `head_race_bot_right`: the trees that choices lead to from
  `race(t, d)`, and its heads.
* `Le.race`: `race` is monotone, for threads with finite support.
* `race_bind`: `race(t, d ; f) = race(t, d) ; ((y, t') ↦ race(t', f y))`, an equation of trees.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U U' Z Z' Y : Type u} [Nominal 𝔸 U] [Nominal 𝔸 U']

namespace Sched

variable {𝒮 : M.Sched}

/-- `T` is `race(t, d)`, or one of its two branches, when neither tree has ended. -/
def RForm (𝒮 : M.Sched) (t : Tree S.R U) (d : Tree S.R Z) (T : Tree S.R (Z × FsTree 𝔸 S U)) :
    Prop :=
  T = 𝒮.race t d ∨ ((∀ u, t ≠ Tree.ret u) ∧ (∀ z, d ≠ Tree.ret z) ∧
    (T = 𝒮.raceL t d ∨ T = 𝒮.raceR t d))

end Sched

end Machine

end SSA
