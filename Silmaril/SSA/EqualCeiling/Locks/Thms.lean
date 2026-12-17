module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.UniformTotal.Levels.Defs
import Silmaril.Proofs.SSA.EqualCeiling.Locks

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

variable {ℓ k t : A} {R H : F} {g z : Part A W F}

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] [Nominal A X] in
/-- A thread can own the whole free lock and a different whole held lock.
The environment owns nothing and the free lock protects the empty part. -/
theorem fits_whole (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem R)
    (c : Tree (thrSigF A F S).R X) :
    FitsAt sem (Cfg.one (tbl2 ℓ R k H) t c (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) none)
      emp (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) :=
  Proofs.fits_whole ne pr ph mem c

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] [Nominal A X] in
/-- At the free half of ℓ the observer holds the other half and owns
a whole free cell at k. The observer holds just one lock. -/
theorem fits_share (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem H)
    (c : Tree (thrSigF A F S).R X) :
    FitsAt sem (Cfg.one (tbl2 k H ℓ R) t c (cell W ℓ (halfCell false R)) none)
      (cell2 W k (LCell.full false H) ℓ (halfCell true R))
      (cell2 W k (LCell.full false H) ℓ (LCell.full true R)) :=
  Proofs.fits_share ne pr ph mem c

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] in
/-- A reservation for the stationary observer and a two-lock table. -/
theorem still_start (ℓ k : A) (R H : F) (t : A) (p g : Part A W F) (D : Finset A) :
    ∃ K, D ⊆ K ∧ Start (Env.still X g) K (tbl2 ℓ R k H) t p none PUnit.unit :=
  Proofs.still_start ℓ k R H t p g D

/-- The complement taking the half to the larger holding. -/
theorem split_whole (ne : ℓ ≠ k) (R H : F) :
    Join (cell W ℓ (halfCell false R)) (cell2 W k (LCell.full true H) ℓ (halfCell false R))
      (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) :=
  Proofs.split_whole ne R H

/-- Everything compatible with the stationary observer is compatible
with the complement. A whole cell excludes every other share at k. -/
theorem swap_held (ne : ℓ ≠ k) (j : Join p (cell2 W k (LCell.full false H) ℓ (halfCell true R)) z) :
    ∃ u, Join p (cell2 W k (LCell.full true H) ℓ (halfCell false R)) u :=
  Proofs.swap_held ne j

omit [Infinite A] [Nominal A F] in
/-- The second key is the unique held lock. The recorded singleton
lockset is exact, including for a holder of only a fraction. -/
theorem one_held (ne : ℓ ≠ k) {cl d : LCell F} (free : cl.held = false) (yes : d.held = true) :
    HeldInv lvl (cell2 W ℓ cl k d) {lvl d.fml} ∧
      TotalBounds.heldLevels lvl (cell2 W ℓ cl k d) = {lvl d.fml} :=
  Proofs.one_held ne free yes

end SSA.Pool.EqualCeiling
