module

public import Silmaril.Proofs.SSA.SeparationComparison.Branches

/-! Finite and infinite sequence tests for Neel Krishnaswami's moving-frame
comparison. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

open MergeRuns

theorem fault_branch_iff :
    FaultAt M E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        FaultAt M p.line D c h (0 : ℕ) n := by
  constructor
  · rintro ⟨B, N, e, k, w, a, κ, hr, j, ha, bad⟩
    obtain ⟨p, n, eq, rfl, stop, hr'⟩ := runs_branch_iff.mp hr
    exact ⟨p, n, eq, rfl, stop, B, N, e, k, w, a, κ, hr', j, ha, bad⟩
  · rintro ⟨p, n, eq, rfl, stop, B, N, e, k, w, a, κ, hr, j, ha, bad⟩
    exact ⟨B, N, e, k, w, a, κ, runs_branch_iff.mpr ⟨p, n, eq, rfl, stop, hr⟩, j, ha, bad⟩

theorem exits_branch_iff {o : Res A (X × W)} :
    M.AExitsTo E D c h q N r o ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.AExitsTo p.line D c h (0 : ℕ) N n o := by
  constructor
  · rintro ⟨B, x, k, e, rfl⟩
    obtain ⟨p, n, eq, er, stop, hr⟩ := runs_branch_iff.mp e.runs
    exact ⟨p, n, eq, er, stop, B, x, k, hr.exits rfl, rfl⟩
  · rintro ⟨p, n, eq, er, stop, B, x, k, e, rfl⟩
    exact ⟨B, x, k, (runs_branch_iff.mpr ⟨p, n, eq, er, stop, e.runs⟩).exits rfl, rfl⟩

theorem covers_branch_iff :
    M.ACovers E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ACovers p.line D c h (0 : ℕ) n := by
  constructor
  · intro hc
    obtain ⟨_, _, _, _, hr⟩ := aCovers_iff.mp hc
    obtain ⟨p, n, eq, er, stop, hr'⟩ := runs_branch_iff.mp hr
    exact ⟨p, n, eq, er, stop, hr'.covers⟩
  · rintro ⟨p, n, eq, er, stop, hc⟩
    obtain ⟨_, _, _, _, hr⟩ := aCovers_iff.mp hc
    exact (runs_branch_iff.mpr ⟨p, n, eq, er, stop, hr⟩).covers

theorem divAt_branch_iff :
    M.ADivAt E D c h q r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ADivAt p.line D c h (0 : ℕ) n := by
  constructor
  · intro hd
    obtain ⟨_, _, _, _, hr, tail⟩ := aDivAt_iff.mp hd
    obtain ⟨p, n, eq, rfl, stop, hr'⟩ := runs_branch_iff.mp hr
    exact ⟨p, n, eq, rfl, stop, hr'.divAt (same_frame_div (E := E) (q := p.state n) rfl tail)⟩
  · rintro ⟨p, n, eq, rfl, stop, hd⟩
    obtain ⟨_, _, _, _, hr, tail⟩ := aDivAt_iff.mp hd
    exact (runs_branch_iff.mpr ⟨p, n, eq, rfl, stop, hr⟩).divAt (same_frame_div (E := p.line) (q := n) rfl tail)

theorem includes_of_lines
    (test : ∀ p : Branch E, p.state 0 = q → Includes M p.line D c d h (0 : ℕ)) :
    Includes M E D c d h q := by
  constructor
  · intro N r o ex
    obtain ⟨p, n, eq, er, stop, hr⟩ := exits_branch_iff.mp ex
    exact exits_branch_iff.mpr ⟨p, n, eq, er, stop, (test p eq).exits _ _ _ hr⟩
  · intro r hc
    obtain ⟨p, n, eq, er, stop, hr⟩ := covers_branch_iff.mp hc
    exact covers_branch_iff.mpr ⟨p, n, eq, er, stop, (test p eq).covers _ hr⟩
  · intro r hd
    obtain ⟨p, n, eq, er, stop, hr⟩ := divAt_branch_iff.mp hd
    exact divAt_branch_iff.mpr ⟨p, n, eq, er, stop, (test p eq).divAt _ hr⟩
  · intro hi
    obtain ⟨p, eq, hr⟩ := infs_branch_iff.mp hi
    exact infs_branch_iff.mpr ⟨p, eq, (test p eq).infs hr⟩

theorem refAlong_iff_lines :
    M.RefAlong c d h ↔ ∀ D f e, (line f e).Fits h (0 : ℕ) →
      Includes M (line f e) D c d h (0 : ℕ) := by
  constructor
  · intro a D f e fit
    exact ⟨a.exits _ _ _ fit, a.covers _ _ _ fit, a.divAt _ _ _ fit, a.infs _ _ _ fit⟩
  · intro test
    have inc (E : Env A W) (D : Finset A) (q : E.Q) (fit : E.Fits h q) :
        Includes M E D c d h q :=
      includes_of_lines fun p eq => test D _ _ (show E.Fits h (p.state 0) from eq.symm ▸ fit)
    exact ⟨fun E D q fit => (inc E D q fit).exits, fun E D q fit => (inc E D q fit).covers,
      fun E D q fit => (inc E D q fit).divAt, fun E D q fit => (inc E D q fit).infs⟩

theorem agreeAlong_iff_lines :
    M.AgreeAlong c d h ↔ ∀ D f e, (line f e).Fits h (0 : ℕ) →
      Includes M (line f e) D c d h (0 : ℕ) ∧ Includes M (line f e) D d c h (0 : ℕ) := by
  rw [agreeAlong_iff, refAlong_iff_lines, refAlong_iff_lines]
  exact ⟨fun t D f e j => ⟨t.1 D f e j, t.2 D f e j⟩,
    fun t => ⟨fun D f e j => (t D f e j).1, fun D f e j => (t D f e j).2⟩⟩

end SSA.SeparationComparison.Proofs
