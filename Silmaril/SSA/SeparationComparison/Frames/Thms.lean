module

public import Silmaril.SSA.SeparationComparison.Frames.Defs
import Silmaril.Proofs.SSA.SeparationComparison.LineTests
import Silmaril.Proofs.SSA.SeparationComparison.Last

/-! Sequence tests for Neel Krishnaswami's *ssa-v2*, parallel §§7.1–7.4.
See `NOTICES/KrishnaswamiSSA` for the pinned source and attribution. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

open MergeRuns

/-- Extract a finite branch without renaming the thread, environment or residual. -/
theorem runs_branch_iff :
    M.ARuns E D c h q B N d k r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ARuns p.line D c h (0 : ℕ) B N d k n :=
  Proofs.runs_branch_iff

/-- One branch witnesses infinitely many marked moves. -/
theorem infs_branch_iff :
    M.AInfs E D c h q ↔
      ∃ p : Branch E, p.state 0 = q ∧ M.AInfs p.line D c h (0 : ℕ) :=
  Proofs.infs_branch_iff

/-- A reachable fault is detectable at the end of a finite sequence. -/
theorem fault_branch_iff :
    FaultAt M E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        FaultAt M p.line D c h (0 : ℕ) n :=
  Proofs.fault_branch_iff

/-- Exit comparison retains the environment names and the restricted thread outcome. -/
theorem exits_branch_iff {o : Res A (X × W)} :
    M.AExitsTo E D c h q N r o ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.AExitsTo p.line D c h (0 : ℕ) N n o :=
  Proofs.exits_branch_iff

/-- Finite cover needs no termination or progress condition on the thread. -/
theorem covers_branch_iff :
    M.ACovers E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ACovers p.line D c h (0 : ℕ) n :=
  Proofs.covers_branch_iff

/-- After the last move the thread may diverge with the frame held fixed. -/
theorem divAt_branch_iff :
    M.ADivAt E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ADivAt p.line D c h (0 : ℕ) n :=
  Proofs.divAt_branch_iff

/-- It suffices to test paths from the specified state at exactly the given known set. -/
theorem includes_of_lines
    (test : ∀ p : Branch E, p.state 0 = q → Includes M p.line D c d h (0 : ℕ)) :
    Includes M E D c d h q :=
  Proofs.includes_of_lines test

/-- Labelled sequences are complete tests for unrestricted refinement. -/
theorem refAlong_iff_lines :
    M.RefAlong c d h ↔ ∀ D f e, (line f e).Fits h (0 : ℕ) →
      Includes M (line f e) D c d h (0 : ℕ) :=
  Proofs.refAlong_iff_lines

/-- Labelled sequences are complete tests for unrestricted agreement. -/
theorem agreeAlong_iff_lines :
    M.AgreeAlong c d h ↔ ∀ D f e, (line f e).Fits h (0 : ℕ) →
      Includes M (line f e) D c d h (0 : ℕ) ∧ Includes M (line f e) D d c h (0 : ℕ) :=
  Proofs.agreeAlong_iff_lines

/-- If room only grows and the names avoid conflicts, move the environment first. -/
theorem last_frame_iff {J : Tree S.R X → W → Prop} (inv : M.PersInv J) (hc : J c h)
    (grow : ∀ i L b j, E.move i L b j → ∀ v, E.Fits v i → E.Fits v j)
    (fit : E.Fits h q) (hd : Disjoint N (supp h)) (bd : Disjoint B (supp (𝔸 := A) (E.frame r))) :
    M.ARuns E D c h q B N d k r ↔
      E.Moves h D q N r ∧ M.ARuns E.still (D ∪ N) c h r B ∅ d k r :=
  Proofs.last_frame_iff inv hc grow fit hd bd

end SSA.SeparationComparison
