module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolAdvanceRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvanceRun.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X}

/-- No thread of the pool is at an action of the model. -/
def Cfg.NoAct (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ (t : 𝔸) (a : (thrSigF 𝔸 Fml S).Act)
    (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
    σ.pool.val t = some (Tree.node a κ, p) → ∀ k, a.kind ≠ .inl k

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A pool with no thread has none at an action of the model. -/
theorem Cfg.NoAct.of_empty {σ : Cfg 𝔸 S W Fml X} (h : σ.pool.dom = ∅) : σ.NoAct :=
  fun t _ _ _ ht => absurd (FMap.mem_dom_of_eq_some ht) (by rw [h]; exact Finset.notMem_empty t)

end Pool

end SSA
