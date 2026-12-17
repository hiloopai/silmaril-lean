module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Send
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start

/-!
# Finite prefixes of one periodic schedule

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open Sys.MarkBudget

variable {D V : Finset ℕ} {σ ρ : Config}

private theorem wait_step (a : system.step (D, σ, .wait) (V, ρ, .wait)) (i : ℕ) :
    scheduled.step (D, σ, ⟨.wait, [], i⟩) (V, ρ, ⟨.wait, [], i⟩) := by
  cases a with
  | mk fit st fresh => exact .mk fit st fresh

private theorem lift_walk {s t : Finset ℕ × Config × Phase} (a : system.SReach s t) (i : ℕ) :
    scheduled.SReach (s.1, s.2.1, ⟨s.2.2, [], i⟩) (t.1, t.2.1, ⟨t.2.2, [], i⟩) := by
  induction a with
  | refl => exact .refl
  | tail _ st ih =>
    apply ih.tail
    cases st with
    | mk fit turn fresh => exact .mk fit turn fresh

private theorem prepend {Z : Type} {S : Sys Z} {s t : Z} {n : ℕ} (path : S.SReach s t)
    (win : Can S n t) : Can S n s := by
  induction path with
  | refl => exact win
  | tail _ e ih => exact ih (.pre (.inl e) win)

private abbrev reset : Letter observer := ⟨_, _, _, _, _, _, rfl, rfl, .clear⟩
private abbrev give : Letter observer := ⟨_, _, _, _, _, _, rfl, rfl, .unlock⟩

private theorem spend (n : ℕ) (D : Finset ℕ) (i : ℕ) :
    Can scheduled n (D, atStage (.spend n), ⟨.wait, [], i⟩) := by
  induction n generalizing D i with
  | zero => exact .zero
  | succ n ih =>
    obtain ⟨V, path, z, fit⟩ := send_block n D
    apply prepend (lift_walk path i)
    let c := run (.spend n)
    let σ := one signal c (share false)
    let H := signal.lkIns 0 (predicate, .held)
    let ρ := σ.withTbl H
    have a := acquire (.num 1) (T := signal) (FMap.val_insert_self _ _ _)
    obtain ⟨y, good⟩ := a.fitsAt_env (σ := σ) trivial fit
    let A := V ∪ ∅ ∪ supp z.1
    have mark : scheduled.move (V, σ, ⟨.wait, [], i⟩) true (A, ρ, ⟨.clear, [reset, give], i + 1⟩) :=
      .mk fit (Read.block _ rfl i) (.node (.node trivial a) (by simp [Lbl.new])) ⟨_, good⟩ (by simp)
    apply Can.more mark
    obtain ⟨w, f⟩ := clear_fit good
    let B := A ∪ ∅ ∪ supp y.1
    have clear : scheduled.move (A, ρ, ⟨.clear, [reset, give], i + 1⟩) false (B, ρ, ⟨.unlock, [give], i + 1⟩) :=
      .mk good (Read.letter reset [give] _) (.quiet rfl) ⟨_, f⟩ (by simp)
    apply Can.pre (.inr ⟨false, clear⟩)
    have b := release (.num 0) (T := H) (FMap.val_insert_self _ _ _)
    have same : H.lkIns 0 (predicate, .free (data (.num 0))) = table := by
      unfold H signal table
      rw [Tbl.lkIns_lkIns, Tbl.lkIns_lkIns]
    rw [same] at b
    let U := B ∪ ∅ ∪ supp w.1
    have sendBack : scheduled.move (B, ρ, ⟨.unlock, [give], i + 1⟩) false
        (U, atStage (.spend n), ⟨.wait, [], i + 1⟩) :=
      .mk f (Read.letter give [] _) (.node (.node trivial b) (by simp [Lbl.new])) (fit_stage _) (by simp)
    exact .pre (.inr ⟨_, sendBack⟩) (ih U (i + 1))

theorem spend_marks (n : ℕ) (D : Finset ℕ) : Can scheduled n (D, atStage (.spend n), ⟨.wait, [], 0⟩) :=
  spend n D 0

theorem many (D : Finset ℕ) (n : ℕ) : Many scheduled (D, atStage (.count n), ⟨.wait, [], 0⟩) := by
  have path : ∀ k, ∃ V, scheduled.SReach (D, atStage (.count n), ⟨.wait, [], 0⟩)
      (V, atStage (.count (n + k)), ⟨.wait, [], 0⟩) := by
    intro k
    induction k with
    | zero => exact ⟨D, .refl⟩
    | succ k ih =>
      obtain ⟨V, p⟩ := ih
      obtain ⟨K, go⟩ := select (n + k) V true
      exact ⟨K, p.tail (wait_step go 0)⟩
  intro k
  obtain ⟨V, p⟩ := path k
  obtain ⟨U, commit⟩ := select (n + k) V false
  exact prepend (p.tail (wait_step commit 0)) (can_le (spend_marks (n + k) U) (by omega))

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
