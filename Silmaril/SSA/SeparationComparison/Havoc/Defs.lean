module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongLocal.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms
public import Silmaril.SSA.MergeRuns.Thms

/-! Action footprints in Neel Krishnaswami's *ssa-v2*, parallel §7.6
and concurrent (A5). See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison
open Nom MergeRuns

/-- A successful step never makes a previously incompatible frame fit.
Allocation can shrink room. Releasing a cell can enlarge it. -/
def NoRelease {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
    (M : Machine A S W) (a : S.Act) : Prop :=
  ∀ {w B x w'}, M.Step (Tree.op a) w B (Tree.ret x) w' → room w' ⊆ room w

end SSA.SeparationComparison
