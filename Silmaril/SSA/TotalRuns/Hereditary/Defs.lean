module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms

/-! Run validity and hereditary totality of the live threads of one pool.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- At its own part each live tree is valid on runs. The names needed
are known and the stop post is compatible with the actual run token.
Threads may have different posts. No premise concerns future pools. -/
def ThreadwiseValid (M : Machine A S W) (sem : F → Set (Part A W F)) (D : Finset A)
    (σ : Cfg A S W F X) : Prop :=
  ∀ i c p, σ.pool.val i = some (c, p) → ∃ V Q Sp, V ⊆ D ∧
    ValidRuns M sem Q Sp V c p ∧ StopOk sem Sp (σ.tok.val i)

/-- Each live thread has a hereditary proof at its current holding.
The reservation, ceiling, lockset and posts can vary by thread. -/
def EachTotCl (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ)
    (D : Finset A) (σ : Cfg A S W F X) : Prop :=
  ∀ i c p, σ.pool.val i = some (c, p) → ∃ V Q Sp m O, V ⊆ D ∧
    TotCl M sem lvl Q Sp V c p m O ∧ StopOk sem (fun U => {r | ∃ K, r ∈ Sp K U}) (σ.tok.val i)

end SSA.TotalRuns.Hereditary
