module

public import Silmaril.SSA.EqualCeiling.Lower.Thms
public import Silmaril.SSA.EqualCeiling.Locks.Thms
public import Silmaril.SSA.CoherentUnion.Progress.Thms
import Silmaril.Proofs.SSA.EqualCeiling.Obstruction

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

open CoherentUnion

variable {ℓ k : A} {R H : F} {Q : PostT A W F X}
  {P : Finset A → Set (X × Part A W F)} {U : Finset A → Set (Part A W F)}

/-- A tree bounding an immediate acquire on the half share and partially
safe there cannot be total on the whole with a second lock held and zero
in the lockset. The numerical ceiling and return post are arbitrary. -/
theorem held_obstruction (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (semFree : ∀ q r, r ∈ sem q → NoHeld r)
    (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem H) (zero : 0 ∈ O)
    {b : Tree (thrSigF A F S).R X}
    (le : LeRet M sem D (acquireN ℓ c) b (cell W ℓ (halfCell false R)))
    (safe : M.SafeDRev sem P U D b (cell W ℓ (halfCell false R))) :
    ¬ M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D b
      (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) m O :=
  Proofs.held_obstruction hw hm he hi h0 hs semFree ne pr ph mem zero le safe

end SSA.Pool.EqualCeiling
