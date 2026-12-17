module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
import Silmaril.Proofs.SSA.EqualCeiling.Lower

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.EqualCeiling

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {pf f : Part A W F} {Q : PostT A W F X} {Sp : PostP A W F}
  {P : Finset A → Set (X × Part A W F)} {U : Finset A → Set (Part A W F)}

/-- If zero belongs to the entry lockset, partial safety on a subpart
without held cells suffices to lower the principal ceiling to zero.
The full part may hold locks. Child ceilings and both posts are unchanged. -/
theorem lower_of_safe_subpart (semFree : ∀ q r, r ∈ sem q → NoHeld r)
    (total : M.SafeDTotRev True sem lvl Q Sp D c pf m O) (zero : 0 ∈ O)
    (split : Join p f pf) (free : NoHeld p) (safe : M.SafeDRev sem P U D c p) :
    M.SafeDTotRev True sem lvl Q Sp D c pf 0 O :=
  Proofs.lower_of_safe_subpart semFree total zero split free safe

end SSA.Pool.EqualCeiling
