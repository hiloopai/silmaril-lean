module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
import Silmaril.Proofs.SSA.RALockRegistry.Knowledge

/-! Names and outbox posts along Neel Krishnaswami's annotated pool runs.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {σ σ' : Cfg A S W F X} {g : Part A W F} {D D' B : Finset A}
  {Q : A → Finset A → Set (X × Part A W F)}

/-- With a supported initial pool and fixed frame, only binders can
extend global knowledge. Every binder enters it, even if later destroyed. -/
theorem pool_names (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hr : RunG M sem g D σ B D' σ') (hc : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) : D' = D ∪ B ∧ Supports (↑D' : Set A) σ' :=
  Proofs.pool_names hI hW hr hc hg

/-- Preserve per-thread posts throughout the run, including results
already moved to the outbox. The posts can increase with knowledge. -/
theorem pool_posts (hQ : ∀ t, Monotone (Q t)) (hr : RunG M sem g D σ B D' σ')
    (hG : GoodQ M sem Q D σ g) (ho : ∀ a u, σ.out.val a = some u → u ∈ Q a D) :
    GoodQ M sem Q D' σ' g ∧ ∀ a u, σ'.out.val a = some u → u ∈ Q a D' :=
  Proofs.pool_posts hQ hr hG ho

end SSA.RALockRegistry
