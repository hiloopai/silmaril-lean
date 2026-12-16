module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Script
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Machine

/-! # Aligning a fixed script with one native machine execution -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption
open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested
open Silmaril.SSA.IndexedLambdaSSA.Nested.Trace

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile}
  {xs : Script Φ α} {a b : Control α Φ} {n i j : Nat}
  {env : LambdaSSA.Semantics.Env α} {r : Region p Φ}

theorem deterministic : LambdaSSA.Semantics.InstrDeterministic (replay xs) := by
  rintro _ _ _ _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩
  exact ⟨congrArg Exchange.reply (Option.some.inj (h.symm.trans k)), rfl⟩

theorem project_step {I : Φ → Value α → σ → Value α → σ → Prop} {state : Nat → σ}
    (ok : Admits I xs state) (step : Step (replay xs) a i b j) : Step I a (state i) b (state j) := by
  cases step with
  | admin h => exact .admin h
  | instruction h => obtain ⟨row, rfl⟩ := h; exact .instruction (ok _ _ row)

private theorem cross (h : Run (replay xs) a i b j) (lo : i ≤ n) (hi : n < j) :
    ∃ e k, xs n = some e ∧ Run (replay xs) a i (.request e.op e.arg k) n := by
  induction h with
  | refl => omega
  | @head a b c i m j step path ih =>
    by_cases hm : m ≤ n
    · obtain ⟨e, k, row, run⟩ := ih hm hi
      exact ⟨e, k, row, .head step run⟩
    · cases step with
      | admin => omega
      | instruction h =>
        have eq : i = n := by have := h.2; omega
        subst n
        exact ⟨_, _, h.1, .refl⟩

theorem consumes_iff : Consumes xs env r n ↔ ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n := by
  constructor
  · intro h
    cases n with
    | zero => exact ⟨_, .refl⟩
    | succ n =>
      obtain ⟨e, row, offered⟩ := h n (by omega)
      obtain ⟨k, path⟩ := offers_iff.mp offered
      exact ⟨.value e.reply k, path.trans (.single (.instruction ⟨row, rfl⟩))⟩
  · rintro ⟨_, path⟩ i hi
    obtain ⟨e, k, row, run⟩ := cross path (Nat.zero_le i) hi
    exact ⟨e, row, offers_iff.mpr ⟨k, run⟩⟩

/-- Every finite run with this script agrees with the same infinite
path. Determinism is needed only for the prescribed replies. -/
private theorem along (h : Run (replay xs) a i b j) {c : Nat → Control α Φ} {m : Nat → Nat}
    (path : ∀ k, Step (replay xs) (c k) (m k) (c (k + 1)) (m (k + 1)))
    (k : Nat) (hc : c k = a) (hm : m k = i) : ∃ l, c l = b ∧ m l = j := by
  induction h generalizing k with
  | refl => exact ⟨k, hc, hm⟩
  | head step _ ih =>
    have next := path k
    rw [hc, hm] at next
    obtain ⟨e, f⟩ := Step.deterministic deterministic next step
    exact ih (k + 1) e f

theorem after_run (h : Run (replay xs) a i b j) (d : Forever (replay xs) a i) : Forever (replay xs) b j := by
  obtain ⟨c, m, hc, hm, path⟩ := d
  obtain ⟨l, hd, hn⟩ := along h path 0 hc hm
  exact ⟨fun i => c (l + i), fun i => m (l + i), hd, hn, fun i => path (l + i)⟩

private theorem unbounded (h : ∀ n, ∃ c, Run (replay xs) a 0 c n) : Forever (replay xs) a 0 := by
  let R := fun x i => ∀ n, ∃ y j, n ≤ j ∧ Run (replay xs) x i y j
  have init : R a 0 := fun n => let ⟨c, run⟩ := h n; ⟨c, n, le_rfl, run⟩
  refine segments R init ?_
  intro x i large
  obtain ⟨_, _, hi, run⟩ := large (i + 1)
  cases run with
  | refl => omega
  | head step _ =>
    refine ⟨_, _, _, _, step, .refl, ?_⟩
    intro n
    obtain ⟨_, _, hn, path⟩ := large (n + i + 1)
    cases path with
    | refl => omega
    | head other tail =>
      obtain ⟨rfl, rfl⟩ := Step.deterministic deterministic step other
      exact ⟨_, _, by omega, tail⟩

theorem productive_of_reaches (h : ∀ n, ∃ c, Run (replay xs) a 0 c n) : Productive xs a := by
  obtain ⟨c, m, hc, hm, path⟩ := unbounded h
  refine ⟨c, m, hc, hm, path, ?_⟩
  intro n
  obtain ⟨_, run⟩ := h n
  obtain ⟨l, _, hit⟩ := along run path 0 hc hm
  exact ⟨l, hit⟩

theorem productive_iff : (∀ n, Consumes xs env r n) ↔ Productive xs (startRegion env r.expand) := by
  simp only [consumes_iff]
  constructor
  · exact productive_of_reaches
  · rintro ⟨c, m, hc, hm, path, hits⟩ n
    have reach (l : Nat) : Run (replay xs) (c 0) (m 0) (c l) (m l) := by
      induction l with
      | zero => exact .refl
      | succ k ih => exact ih.trans (.single (path k))
    obtain ⟨l, rfl⟩ := hits n
    exact ⟨_, hc ▸ hm ▸ reach l⟩

theorem spins_iff (endRow : xs n = none) : Forever (replay xs) a n ↔ Spins a := by
  constructor
  · rintro ⟨c, m, hc, hm, path⟩
    have admin {a b : Control α Φ} {i : Nat} (h : Step (replay xs) a n b i) : i = n ∧ Admin a b := by
      cases h with
      | admin h => exact ⟨rfl, h⟩
      | instruction h => exact (by have := endRow.symm.trans h.1; contradiction)
    have eq (k : Nat) : m k = n := by
      induction k with
      | zero => exact hm
      | succ k ih => exact (admin (ih ▸ path k)).1
    exact ⟨c, hc, fun k => (admin (eq k ▸ path k)).2⟩
  · rintro ⟨c, hc, path⟩
    exact ⟨c, fun _ => n, hc, rfl, fun k => .admin (path k)⟩

theorem silent_iff (endRow : xs n = none) :
    (Consumes xs env r n ∧ (execute xs env r).diverges 0) ↔
      ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n ∧ Spins c := by
  rw [consumes_iff, execute, forever_iff]
  constructor
  · rintro ⟨⟨c, path⟩, h⟩
    exact ⟨c, path, (spins_iff endRow).mp (after_run path h)⟩
  · rintro ⟨c, path, tail⟩
    exact ⟨⟨c, path⟩, ((spins_iff endRow).mpr tail).prepend path⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace
