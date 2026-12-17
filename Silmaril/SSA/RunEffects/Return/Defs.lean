module

public import Silmaril.SSA.RunEffects.Reservation.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-!
# Does the part admit a run?

Silmaril's explicit start condition for (E2) of **Neel Krishnaswami**,
`notes/concurrent/invariant-safety.md` §7.2. A stationary observer
suffices. The start may reserve more names than the tree.
-/

@[expose] public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

def Admits (sem : F → Set (Part A W F)) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∃ K g t T o, Start (Pool.Env.still X g) K T t p o PUnit.unit ∧ Fits sem (Cfg.one T t c p o) g

end SSA.RunEffects.Reserved
