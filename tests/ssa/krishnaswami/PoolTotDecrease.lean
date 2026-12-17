module

import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels.Thms

/-! A client of Neel Krishnaswami's local obstruction for total acquisition. -/

namespace SSA.LevelsClient

open Nom Pool SepAlg Machine
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

/-- A necessary condition at consecutive takes, with no assumptions
about the second invariant, later releases or the machine's actions. -/
private theorem decreases {Q : PostT A W F X} {Sp : PostP A W F}
    {D : Finset A} {m : WithTop ℕ} {O : Finset ℕ}
    {p : Part A W F} {a b : A} {P R : F} {r : Tree (thrSigF A F S).R X}
    (first : p.2.2.1.val a = some (LCell.full false P))
    (second : p.2.2.1.val b = some (LCell.full false R))
    (diff : a ≠ b) (empty : emp ∈ sem P)
    (total : M.SafeDTotRev True sem lvl Q Sp D (acquireN a (acquireN b r)) p m O) :
    lvl R < lvl P :=
  lt_of_not_ge fun h => SC.Pool.not_safeDTot_acquire_acquire first second diff empty h total

end SSA.LevelsClient
