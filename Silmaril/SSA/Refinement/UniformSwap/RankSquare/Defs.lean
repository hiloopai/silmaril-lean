module

public import Silmaril.SSA.Refinement.UniformSwap.Rank.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Entry.Thms

/-!
# Testing one projected SC round

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- Transfer a single demand in every named observer, starting in
a pool with one thread. The observer can represent other threads. -/
def RankAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (k : Test.{u})
    (D : Finset 𝔸) (a b : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml Z) [MulAction (FinPerm 𝔸) E.Q] T t o q, Start E D T t p o q →
    Fits sem (Cfg.one T t a p o) (E.part q) →
    Pass (sys M sem E) k (D, Cfg.one T t a p o, q) → Pass (sys M sem E) k (D, Cfg.one T t b p o, q)

/-- Test the projected single body at every admitted input. -/
def RoundRank (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∀ k D x p, sd ∪ supp x ⊆ D → (x, p) ∈ J D →
    RankAt M sem k D (Tree.bind (c x) (Tree.rmap τ)) (c' (τ x)) p

end SSA.Pool.UniformSwap
