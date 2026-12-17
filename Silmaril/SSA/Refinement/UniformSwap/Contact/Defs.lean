module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms

/-!
# Private names at the interface of an SC pool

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

/-- A state of Krishnaswami's pool system. -/
abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

/-- The pool and the observer each distinguish the renaming. -/
def Shared (π : FinPerm A) (s : State S E) : Prop :=
  π • s.2.1 ≠ s.2.1 ∧ π • s.2.2 ≠ s.2.2

/-- One actual move whose label or resulting part distinguishes the
renaming. Extra reservations in `N` need not be invariant. -/
def Touch (sem : F → Set (Part A W F)) (π : FinPerm A) (s : State S E)
    (b : Bool) (t : State S E) : Prop :=
  EMove sem E.part (fun q B N l r => E.move q B N l b r ∧
    (π • l ≠ l ∨ π • E.part r ≠ E.part r)) s t

/-- Contact on an infinitely marked run, before either side forgets.
After the move the name need no longer be shared. This finite prefix
has a single, infinitely marked extension. -/
inductive BeforeForget (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] (π : FinPerm A) : State S E → Prop
  | touch {s b t} : Shared π s → Touch sem π s b t → (sys M sem E).Inf t →
      BeforeForget M sem E π s
  | pre {s t} : Shared π s → (sys M sem E).tr s t →
      BeforeForget M sem E π t → BeforeForget M sem E π s

end SSA.Pool.UniformSwap.Contact
