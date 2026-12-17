module

public import Silmaril.SSA.RunCong.Closed.Adequacy.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Transfer

/-! What each clause of Krishnaswami’s run order transfers to the closed scheduler. -/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

/-- Given fault-free inclusion of the ordinary outcomes, blocking is the
only additional test for the original `outPlus`. -/
theorem OutLe.outPlus_iff {a b : Tree S.R X} (h : OutLe (M.out a w) (M.out b w)) :
    OutLe (M.outPlus a w) (M.outPlus b w) ↔ (M.Blocked a w → M.Blocked b w) :=
  RunCong.Closed.Proofs.outPlus_iff h

open Refinement.ClosedOutcomes

variable (eqv : M.Equivariant) (le : LeRet M sem s c d p) (hs : s ⊆ D)
  (start : Start (Env.still X g) D Tbl.nil t p none .unit)
  (fit : FitsAt sem (Cfg.closed t c p) g (w, τ))

include eqv le hs start fit

/-- Ends preserve the nominal result, including the private final names. -/
theorem LeR.exitsTo_closed_runs (ni : M.NoInvent) {r : Res A (X × W)}
    (h : M.withSched.ExitsTo (run (St.init c.forget)) w r) :
    M.withSched.ExitsTo (run (St.init d.forget)) w r :=
  RunCong.Closed.Proofs.exits eqv le hs start fit ni h

/-- Divergence transfers without an assumption on base blocking or name invention. -/
theorem LeR.diverges_closed_runs (h : M.withSched.Diverges (run (St.init c.forget)) w) :
    M.withSched.Diverges (run (St.init d.forget)) w :=
  RunCong.Closed.Proofs.diverges eqv le hs start fit h

/-- The fifth clause transports a possible block under I0. -/
theorem LeR.blocked_closed_runs (h0 : ∀ a w, M.step a w ≠ some ∅)
    (h : M.withSched.Blocked (run (St.init c.forget)) w) :
    M.withSched.Blocked (run (St.init d.forget)) w :=
  (RunCong.Closed.Proofs.blocked_iff eqv le hs start fit).mpr
    (fun he => (not_reachesEmpty h0 he).elim) h

/-- Both scheduler results are defined and the first is included in the second. -/
theorem LeRet.out_at_runs (ni : M.NoInvent) :
    OutLe (M.withSched.out (run (St.init c.forget)) w)
      (M.withSched.out (run (St.init d.forget)) w) :=
  RunCong.Closed.Proofs.out eqv le hs start fit ni

/-- Exact criterion at a fitting start without I0. An empty base outcome
below must have a witness of either form of blocking above. -/
theorem LeRet.outPlus_closed_runs_iff (ni : M.NoInvent) :
    OutLe (M.withSched.outPlus (run (St.init c.forget)) w)
      (M.withSched.outPlus (run (St.init d.forget)) w) ↔
    (ReachesEmpty M sem g D (Cfg.closed t c p) →
      StuckAt M sem (Env.still X g) D (Cfg.closed t d p) .unit .unit ∨
        ReachesEmpty M sem g D (Cfg.closed t d p)) :=
  (LeRet.out_at_runs eqv le hs start fit ni).outPlus_iff.trans
    (RunCong.Closed.Proofs.blocked_iff eqv le hs start fit)

/-- Inclusion with arbitrary initial tokens fitting the empty table. -/
theorem LeRet.outPlus_at_runs (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅) :
    OutLe (M.withSched.outPlus (run (St.init c.forget)) w)
      (M.withSched.outPlus (run (St.init d.forget)) w) :=
  (LeRet.out_at_runs eqv le hs start fit ni).outPlus_iff.mpr
    (LeR.blocked_closed_runs eqv le hs start fit h0)

end SSA.Pool
