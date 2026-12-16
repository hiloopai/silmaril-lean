module

public import Silmaril.SSA.ClosedPoolSafety.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms

@[expose] public section

/-!
# Effects of closed programs in Neel Krishnaswami's concurrent SSA

These predicates describe states of the actual scheduler of *ssa-v2*,
`notes/concurrent/theorems.md` (T5). See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

universe u
namespace SSA.EffectResults
open Nom SepAlg
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]

/-- No children or locks, and no thread node, including `stop`, at any tree root. -/
def Solo (s : St A S X) : Prop :=
  s.thr = FMap.empty ∧ s.lk = FMap.empty ∧
    ∀ (i : Thr A) (k : ThrKind.{u}) (v : (thrSig A S).Arg (.inr k)) κ,
      s.tree i ≠ some (Tree.node ⟨.inr k, v⟩ κ)

/-- No scheduler thread operation is reached, including at the initial pool. -/
def NoThreads (M : Machine A S W) (s : St A S X) (w : W) : Prop :=
  ∀ s' w', M.PoolReaches s w s' w' → Solo s'

end SSA.EffectResults
