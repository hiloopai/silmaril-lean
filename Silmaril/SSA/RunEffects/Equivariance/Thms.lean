module

public import Silmaril.SSA.RunEffects.Equivariance.Defs
import Silmaril.Proofs.SSA.RunEffects.Equivariance.Order

/-!
# Equivariance of open SC refinement on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his run order at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

variable {D : Finset A} {p : Part A W F} {c b : Tree (thrSigF A F S).R X}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ τ : Cfg A S W F X}

/-- A permutation may move the observer's permanent names. -/
theorem Env.Named.permuted (h : E.Named D) (π : FinPerm A) :
    (E.permuted π).Named (D.map π.toEmbedding) :=
  Proofs.Equivariance.named h π

/-- Transport all the data and support conditions of a named start. -/
theorem Start.permuted (h : Start E D T t p o q) (π : FinPerm A) :
    Start (E.permuted π) (D.map π.toEmbedding) (π • T) (π t) (π • p) (π • o) (π • q) :=
  Proofs.Equivariance.start h π

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include he hs

/-- Rename an entire run, including the states of the observer.
The permutation need not fix any atom. -/
theorem sys_permuted (π : FinPerm A) :
    Sys.Sim (sys M sem E) (sys M sem (E.permuted π)) (fun x y => y = stSmul π x) :=
  (Proofs.Equivariance.rename E π).sim he hs

/-- At a fixed observer all five comparisons are invariant when
the observer, initial state and both configurations move together. -/
theorem PoolLeR.permuted_iff (π : FinPerm A) :
    PoolLeR M sem (E.permuted π) (D.map π.toEmbedding) (π • σ) (π • τ) (π • q) ↔
      PoolLeR M sem E D σ τ q :=
  (Proofs.Equivariance.rename E π).order_iff he hs

/-- No monotonicity or equivariance of the two posts is required.
Both the index and the member move with the tree. -/
theorem ValidRuns.perm (h : ValidRuns M sem Post Sp D c p) (π : FinPerm A) :
    ValidRuns M sem (permPost π Post) (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.Equivariance.valid he hs h π

/-- Open refinement with the transported stop post. -/
theorem LeR.permPost (h : LeR M sem Sp D c b p) (π : FinPerm A) :
    LeR M sem (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • b) (π • p) :=
  Proofs.Equivariance.le he hs h π

/-- The empty stop post is invariant. The inverse permutation
reflects the order. Neither implication needs W1. -/
theorem LeRet.perm_iff (π : FinPerm A) :
    LeRet M sem (D.map π.toEmbedding) (π • c) (π • b) (π • p) ↔ LeRet M sem D c b p :=
  Proofs.Equivariance.le_iff he hs π

omit he hs

/-- Forward rule in the usual W1, machine, formula order for run
effects. Use `LeRet.perm_iff` to omit W1. -/
theorem LeRet.perm (h : LeRet M sem D c b p) (_hw : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm A) : LeRet M sem (D.map π.toEmbedding) (π • c) (π • b) (π • p) :=
  (LeRet.perm_iff he hs π).mpr h

end SSA.Pool

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (perm perm_iff)
end SSA.SC.Pool.LeRet
