module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Defs

/-!
# Tracking private names along a single pool execution

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

/-- Track an atom until either side can be supported without it. -/
def retained (s : State S E) (I : Set A) : Set A :=
  {i ∈ I | ¬ Supports (↑(s.1.erase i) : Set A) s.2.1 ∧
            ¬ Supports (↑(s.1.erase i) : Set A) s.2.2}

/-- Neither the label nor the new observer part needs the tracked atom. -/
def avoids (i : A) (l : MvLbl A W F X) (t : State S E) : Prop :=
  Supports (↑(t.1.erase i) : Set A) l ∧ Supports (↑(t.1.erase i) : Set A) (E.part t.2.2)

/-- The original pool, with a shrinking set of tracked names. Keep
all steps and exactly those moves that avoid the still-shared names.
No name is made or reserved by this test. -/
def watch (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] : Sys (State S E × Set A) where
  bot u := (sys M sem E).bot u.1
  step u v := (sys M sem E).step u.1 v.1 ∧ v.2 = retained u.1 u.2
  move u b v := EMove sem E.part (fun q B N l q' => E.move q B N l b q' ∧
    ∀ i ∈ retained u.1 u.2, avoids i l v.1) u.1 v.1 ∧ v.2 = retained u.1 u.2

end SSA.Pool.UniformSwap.Contact
