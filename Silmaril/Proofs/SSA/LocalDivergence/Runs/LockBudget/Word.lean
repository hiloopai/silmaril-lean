module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Send
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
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

private theorem prepend {Z : Type} {S : Sys Z} {s t : Z} {n : ℕ} (path : S.Reach s t)
    (win : Can S n t) : Can S n s := by
  induction path with
  | refl => exact win
  | tail _ e ih => exact ih (.pre e win)

private abbrev reset : Letter observer := ⟨_, _, _, _, _, _, rfl, rfl, .clear⟩
private abbrev give : Letter observer := ⟨_, _, _, _, _, _, rfl, rfl, .unlock⟩

namespace Sender

variable {s : Sender} (fitting : s.Fitting)

include fitting

theorem block {u v : Stage} (h : run u = send (run v)) (D : Finset ℕ) (i : ℕ) :
    ∃ K a b, scheduled.SReach (D, s.ready u, ⟨.wait, [], i⟩) a ∧
      scheduled.move a true b ∧ scheduled.Reach b (K, s.ready v, ⟨.wait, [], i + 1⟩) := by
  obtain ⟨V, path, z, fit⟩ := send_block fitting h D
  let c := run v
  let σ := s.place signal c (share false)
  let H := signal.lkIns 0 (predicate, .held)
  let ρ := σ.withTbl H
  have a := acquire (.num 1) (T := signal) (FMap.val_insert_self _ _ _)
  obtain ⟨y, good⟩ := a.fitsAt_env (σ := σ) trivial fit
  let A := V ∪ ∅ ∪ supp z.1
  have mark : scheduled.move (V, σ, ⟨.wait, [], i⟩) true (A, ρ, ⟨.clear, [reset, give], i + 1⟩) :=
    .mk fit (Read.block _ rfl i) (.node (.node trivial a) (by simp [Lbl.new])) ⟨_, good⟩ (by simp)
  obtain ⟨w, f⟩ := clear_fit good
  let B := A ∪ ∅ ∪ supp y.1
  have clear : scheduled.move (A, ρ, ⟨.clear, [reset, give], i + 1⟩) false (B, ρ, ⟨.unlock, [give], i + 1⟩) :=
    .mk good (Read.letter reset [give] _) (.quiet rfl) ⟨_, f⟩ (by simp)
  have b := release (.num 0) (T := H) (FMap.val_insert_self _ _ _)
  have same : H.lkIns 0 (predicate, .free (data (.num 0))) = table := by
    unfold H signal table
    rw [Tbl.lkIns_lkIns, Tbl.lkIns_lkIns]
  rw [same] at b
  let U := B ∪ ∅ ∪ supp w.1
  have sendBack : scheduled.move (B, ρ, ⟨.unlock, [give], i + 1⟩) false
      (U, s.ready v, ⟨.wait, [], i + 1⟩) :=
    .mk f (Read.letter give [] _) (.node (.node trivial b) (by simp [Lbl.new])) (ready_fits fitting _) (by simp)
  exact ⟨U, _, _, lift_walk path i, mark, (Sys.Reach.move clear).trans (.move sendBack)⟩

private theorem spend (n : ℕ) (D : Finset ℕ) (i : ℕ) :
    Can scheduled n (D, s.ready (.spend n), ⟨.wait, [], i⟩) := by
  induction n generalizing D i with
  | zero => exact .zero
  | succ n ih =>
    obtain ⟨K, _, _, p, mark, q⟩ := block fitting (spend_eq n) D i
    exact prepend p.reach (.more mark (prepend q (ih K (i + 1))))

theorem spend_marks (n : ℕ) (D : Finset ℕ) : Can scheduled n (D, s.ready (.spend n), ⟨.wait, [], 0⟩) :=
  spend fitting n D 0

private theorem choose_budget (D : Finset ℕ) (n k : ℕ) :
    ∃ V, scheduled.SReach (D, s.ready (.count n), ⟨.wait, [], 0⟩)
      (V, s.ready (.spend (n + k)), ⟨.wait, [], 0⟩) := by
  have path : ∀ k, ∃ V, scheduled.SReach (D, s.ready (.count n), ⟨.wait, [], 0⟩)
      (V, s.ready (.count (n + k)), ⟨.wait, [], 0⟩) := by
    intro k
    induction k with
    | zero => exact ⟨D, .refl⟩
    | succ k ih =>
      obtain ⟨V, p⟩ := ih
      obtain ⟨K, go⟩ := select fitting (count_eq (n + k)) V true
      exact ⟨K, p.tail (wait_step go 0)⟩
  obtain ⟨V, p⟩ := path k
  obtain ⟨A, test⟩ := select fitting (count_eq (n + k)) V false
  obtain ⟨U, commit⟩ := select fitting (trial_eq (n + k)) A true
  exact ⟨U, (p.tail (wait_step test 0)).tail (wait_step commit 0)⟩

theorem many (D : Finset ℕ) (n : ℕ) : Many scheduled (D, s.ready (.count n), ⟨.wait, [], 0⟩) := by
  intro k
  obtain ⟨U, p⟩ := choose_budget fitting D n k
  exact prepend p.reach (can_le (spend_marks fitting (n + k) U) (by omega))

theorem finish (U : Finset ℕ) (n : ℕ) :
    ∃ V, scheduled.Reach (U, s.ready (.count 0), ⟨.wait, [], 0⟩) (V, s.ready (.spend 0), ⟨.wait, [], n⟩) := by
  have walk : ∀ m D i, ∃ U, scheduled.Reach (D, s.ready (.spend m), ⟨.wait, [], i⟩)
      (U, s.ready (.spend 0), ⟨.wait, [], i + m⟩) := by
    intro m
    induction m with
    | zero => exact fun D _ => ⟨D, .refl _⟩
    | succ m ih =>
      intro D i
      obtain ⟨K, _, _, a, mark, b⟩ := block fitting (spend_eq m) D i
      obtain ⟨U, p⟩ := ih K (i + 1)
      rw [show i + 1 + m = i + (m + 1) by omega] at p
      exact ⟨U, a.reach.trans ((Sys.Reach.move mark).trans (b.trans p))⟩
  obtain ⟨D, p⟩ := choose_budget fitting U 0 n
  obtain ⟨U, path⟩ := walk n D 0
  rw [Nat.zero_add] at p path
  exact ⟨U, p.reach.trans path⟩

theorem unlimited (D : Finset ℕ) : scheduled.Inf (D, s.ready .extra, ⟨.wait, [], 0⟩) := by
  obtain ⟨V, first⟩ := select fitting extra_eq D true
  apply Sys.Inf.of_reach (.step (wait_step first 0))
  let P := fun t => ∃ D i, scheduled.Reach t (D, s.ready .serve, ⟨.wait, [], i⟩)
  refine ⟨P, ⟨V, 0, .refl _⟩, ?_⟩
  rintro t ⟨D, i, walk⟩
  obtain ⟨K, a, b, path, mark, back⟩ := block fitting serve_eq D i
  exact ⟨a, b, walk.trans path.reach, mark, K, i + 1, back⟩

end Sender

theorem spend_marks (n : ℕ) (D : Finset ℕ) : Can scheduled n (D, atStage (.spend n), ⟨.wait, [], 0⟩) := by
  rw [← Sender.solo_ready]; exact Sender.spend_marks Sender.fitting_solo n D

theorem many (D : Finset ℕ) (n : ℕ) : Many scheduled (D, atStage (.count n), ⟨.wait, [], 0⟩) := by
  rw [← Sender.solo_ready]; exact Sender.many Sender.fitting_solo D n

theorem finish (n : ℕ) :
    ∃ V, scheduled.Reach (names, initial, ⟨.wait, [], 0⟩) (V, atStage (.spend 0), ⟨.wait, [], n⟩) := by
  simpa only [Sender.solo_ready, initial] using Sender.finish Sender.fitting_solo names n

theorem unlimited (D : Finset ℕ) : scheduled.Inf (D, atStage .extra, ⟨.wait, [], 0⟩) := by
  rw [← Sender.solo_ready]; exact Sender.unlimited Sender.fitting_solo D

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
