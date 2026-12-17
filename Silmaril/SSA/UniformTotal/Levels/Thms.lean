module

public import Silmaril.SSA.UniformTotal.Levels.Defs
import Silmaril.Proofs.SSA.UniformTotal.Levels

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.TotalBounds

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m m' : WithTop ℕ} {O : Finset ℕ}

variable {Q : PostT A W F X} {Sp : PostP A W F}

/-- The portion of the tracked lockset outside the held cells is
constant along a totally safe thread. A forked child keeps its own post. -/
theorem track (semFree : ∀ f v, v ∈ sem f → NoHeld v)
    (h : M.SafeDTotRev True sem lvl Q Sp D c p m O) (hi : HeldInv lvl p O) :
    M.SafeDTotRev True sem lvl (fun L B => {y | y ∈ Q L B ∧ HeldInv lvl y.2 L ∧
      extra lvl y.2 L = extra lvl p O}) Sp D c p m O :=
  Proofs.track semFree h hi

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
/-- At identical ownership and with the same extra levels, compatible
locksets agree. The extra levels need not be empty. -/
theorem same_lockset {L : Finset ℕ} (h : HeldInv lvl p O) (h' : HeldInv lvl p L)
    (same : extra lvl p O = extra lvl p L) : O = L :=
  Proofs.same_lockset h h' same

end SSA.Pool.TotalBounds
