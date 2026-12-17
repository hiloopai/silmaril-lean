module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
import Silmaril.Proofs.SSA.UniformTotal.Meet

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

variable {Q Q' : PostT A W F X} {Sp Sp' : PostP A W F}

/-- A single tree checked at two ceilings and the same lockset can satisfy
both postconditions together at the first ceiling. -/
theorem meet (h : M.SafeDTotRev True sem lvl Q Sp D c p m O)
    (h' : M.SafeDTotRev True sem lvl Q' Sp' D c p m' O) :
    M.SafeDTotRev True sem lvl (fun L K => Q L K ∩ Q' L K)
      (fun L K => Sp L K ∩ Sp' L K) D c p m O :=
  Proofs.meet h h'

end SSA.Pool.TotalBounds
