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


section Programs

open Ref ClosedPoolSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : Sig} {H : Type} [NomSepAlg 𝔸 H]
  {I : Model 𝔸 S₀ H} {T : ThrModel I} {Y : S₀.Ty}

/-- The literal scheduler outcome in the full ghost machine. Outer `none` is a
fault. An inner `none` is divergence. Ordinary exits bind their fresh names. -/
noncomputable abbrev outcomes (r : CTm T [] (.arr Y) .reg) (w : H) :=
  I.M.withSched.out (run (closedPool r)) w

/-- The three predictions of T5. The deterministic case uses the thread
generators of the pinned calculus. They exclude every operation except stop. -/
def Result (r : CTm T [] (.arr Y) .reg) (w : H) : Pred → Prop
  | .nb => ∃ O, outcomes r w = some O ∧ O.Nonempty
  | .det => NoThreads I.M (closedPool r) w ∧ ∃ o, outcomes r w = some {o}
  | .ro => NoThreads I.M (closedPool r) w ∧
      (outcomes r w = some {none} ∨ ∃ x, outcomes r w = some {some (Res.mk ∅ (x, w))})

end Programs
end SSA.EffectResults
