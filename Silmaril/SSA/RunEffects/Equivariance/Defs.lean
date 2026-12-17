module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# Changing the names of a pool observer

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

/-- Transport an observer by `π`. Its state space and permutation
action stay the same. At `π • q` the part is the image of the old
part at `q`. Moves use the inverse image of every name-bearing
argument and keep the mark bit unchanged. -/
@[expose] def Env.permuted (E : Env A W F X) [MulAction (FinPerm A) E.Q]
    (π : FinPerm A) : Env A W F X where
  Q := E.Q
  part q := π • E.part (π⁻¹ • q)
  move q B N l b q' :=
    E.move (π⁻¹ • q) (B.map π⁻¹.toEmbedding) (N.map π⁻¹.toEmbedding) (π⁻¹ • l) b (π⁻¹ • q')

instance (π : FinPerm A) : MulAction (FinPerm A) (E.permuted π).Q :=
  inferInstanceAs (MulAction (FinPerm A) E.Q)

/-- Transport both the index and the values of a name-indexed post.
In particular the constant empty and universal posts are unchanged. -/
@[expose] def permPost {Y : Type u} [MulAction (FinPerm A) Y] (π : FinPerm A)
    (P : Finset A → Set Y) (D : Finset A) : Set Y :=
  {y | π⁻¹ • y ∈ P (D.map π⁻¹.toEmbedding)}

end SSA.Pool
