module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Defs

/-! Neel Krishnaswami’s proposed tight observer and the two simulation relations.
Independent formalization of §4.15 of his refinement note at 710257e1.
See `Silmaril/SSA/PoolTight/README.md` and `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u
namespace SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u}

/-- Read the learnt set of each observer move as its made set. -/
def Env.tightened (E : Env A W F X) : Env A W F X where
  Q := E.Q
  part := E.part
  move q B N l b q' := N = B ∧ ∃ L, E.move q B L l b q'

instance Env.tightenedMulAction [DecidableEq A] (E : Env A W F X) [MulAction (FinPerm A) E.Q] :
    MulAction (FinPerm A) E.tightened.Q := inferInstanceAs (MulAction (FinPerm A) E.Q)

variable [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {E : Env A W F X}

namespace Tight

/-- Scheduler knowledge, pool and observer state. -/
abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

/-- The second state keeps the same pool and observer with a reservation contained in the first. -/
def Projects (u v : State S E) : Prop := v.1 ⊆ u.1 ∧ v.2 = u.2

variable [MulAction (FinPerm A) E.Q]

/-- The tight state is supported. Its renaming agrees with the original
state except that the latter can reserve additional names. -/
def Related (G : Finset A) (u v : State S E) : Prop :=
  Known E.tightened u.1 u.2.1 u.2.2 ∧ G ⊆ u.1 ∧
    ∃ π : FinPerm A, (∀ a ∈ G, π a = a) ∧ Projects v (stSmul π u)

end Tight
end SSA.Pool
