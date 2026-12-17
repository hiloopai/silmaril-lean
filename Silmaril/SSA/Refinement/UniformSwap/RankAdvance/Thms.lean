module

public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankAdvance

/-!
# Scheduling a local instruction before a mark test

Public access to Silmaril's ordinal extension of **Neel Krishnaswami**'s
local-first rule in *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.Pool.UniformSwap
open Sys.MarkRank Nom SepAlg
open scoped ProdAlg

variable {A W F Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A Y]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q] {D : Finset A}
  {σ : Cfg A S W F Y} {q : E.Q} {p : Part A W F} {t : A} {i : S.Kind} {v : S.Arg i}
  {κ : (thrSigF A F S).R ⟨.inl i, v⟩ → Tree (thrSigF A F S).R Y}

/-- One immediate step of the specified thread preserves the whole
well-founded test, including all its conjuncts. The actor may have siblings. -/
theorem advance_test (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
    (loc : M.LocalAct ⟨i, v⟩) (fin : LocalDivergence.FiniteBranching M sem Y)
    (nb : ∀ g w, Join p.1 g w → M.step ⟨i, v⟩ w ≠ some ∅)
    (kn : Known E D σ q) (gd : GoodRev M sem D σ (E.part q))
    (ht : σ.pool.val t = some (Tree.node ⟨.inl i, v⟩ κ, p)) (k : Test.{u})
    (yes : Pass (sys M sem E) k (D, σ, q)) :
    ∃ w, SStep M sem E t (D, σ, q) w ∧ Pass (sys M sem E) k w :=
  Proofs.advance_test hw hp he hi hs loc fin nb kn gd ht k yes

end SSA.Pool.UniformSwap
