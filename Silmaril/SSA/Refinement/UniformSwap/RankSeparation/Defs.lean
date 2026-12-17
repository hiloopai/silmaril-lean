module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankGap.Thms

/-!
# A separation at the single projected body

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

/-- A distinguishing rank test at a *single projected body*, with
the same admitted input, resource, table and named observer on both sides. -/
def RoundGap (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  ∃ D x p, sd ∪ supp x ⊆ D ∧ (x, p) ∈ J D ∧
    ∃ (E : Env 𝔸 W Fml (Y ⊕ A')) (_ : MulAction (FinPerm 𝔸) E.Q), ∃ T t o q,
      Start E D T t p o q ∧
      let l := Cfg.one T t (Tree.bind (c x) (Tree.rmap τ)) p o
      Fits sem l (E.part q) ∧
        Sys.MarkRank.Gap (sys M sem E) (D, l, q) (sys M sem E) (D, Cfg.one T t (c' (τ x)) p o, q)

end SSA.Pool.UniformSwap
