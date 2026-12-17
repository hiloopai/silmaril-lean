module

public import Silmaril.SSA.RunCong.Closed.Simulation.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Adequacy

/-! Neel Krishnaswami’s (P5) on runs, with the original nominal outcomes. -/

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

open Refinement.ClosedOutcomes

/-- (P5) with state validity. No individual thread triple is needed. -/
theorem RelRuns.outPlus (eqv : M.Equivariant) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hr : RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p)) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      some (closedPlus M sem t g D (Cfg.closed t c p)) :=
  RunCong.Closed.Proofs.outPlus_eq eqv h0 hr

variable (eqv : M.Equivariant) (hv : ValidRuns M sem Q (fun _ => ∅) s c p)
  (hs : s ⊆ D) (start : Start (Env.still X g) D Tbl.nil t p none .unit)
  (fit : FitsAt sem (Cfg.closed t c p) g (w, τ))

include eqv hv hs start fit

/-- (P5) at an eligible start. I0 suffices for the three pool tags to give
the entire scheduler answer, including fault exclusion. -/
theorem ValidRuns.outPlus_closed (h0 : ∀ a w, M.step a w ≠ some ∅) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      some (closedPlus M sem t g D (Cfg.closed t c p)) :=
  (RelRuns.of_validRuns hv hs start fit).outPlus eqv h0

/-- (P5) for exits up to the actual names bound on the run. -/
theorem exitsTo_closed_iff_runs {r : Res A (X × W)} :
    M.withSched.ExitsTo (run (St.init c.forget)) w r ↔
      some (some r) ∈ closedPlus M sem t g D (Cfg.closed t c p) :=
  (Refinement.SchedulerAdequacy.of_validRuns hv hs start fit).exits eqv

/-- With no invention of names, the private part of the result is
determined by its support outside the initial reservation. -/
theorem exitsTo_closed_iff_ends_runs (ni : M.NoInvent) {r : Res A (X × W)} :
    M.withSched.ExitsTo (run (St.init c.forget)) w r ↔
      ∃ σ' x p' w' τ', Ends M sem (Env.still X g) D (Cfg.closed t c p) .unit σ' .unit ∧
        σ'.out.val t = some (x, p') ∧ FitsAt sem σ' g (w', τ') ∧
        r = Res.mk (supp (x, w') \ D) (x, w') :=
  (Refinement.SchedulerAdequacy.of_validRuns hv hs start fit).ends eqv ni
    (supp_whole_closed (hv.mono hs).sup fit start.id (start.env.supp_part subset_rfl start.state) start.part)

/-- (P5) for divergence, including bottom. -/
theorem diverges_closed_iff_divAt_runs :
    M.withSched.Diverges (run (St.init c.forget)) w ↔
      DivAt M sem (Env.still X g) D (Cfg.closed t c p) .unit .unit :=
  (Refinement.SchedulerAdequacy.of_validRuns hv hs start fit).divergence eqv

/-- (P5) for joint deadlock. Run validity supplies fault exclusion. -/
theorem blocked_closed_iff_stuckAt_runs (h0 : ∀ a w, M.step a w ≠ some ∅) :
    M.withSched.Blocked (run (St.init c.forget)) w ↔
      StuckAt M sem (Env.still X g) D (Cfg.closed t c p) .unit .unit :=
  ((Refinement.SchedulerAdequacy.of_validRuns hv hs start fit).blocked_iff eqv).trans
    (or_iff_left (not_reachesEmpty h0))

end SSA.Pool
