module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Script
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Machine
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Replay

/-! # Detecting structural failure after exactly the prescribed exchanges -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption
open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested
open Silmaril.SSA.IndexedLambdaSSA.Nested.Trace

universe u v
variable {Φ : Type u} {α : Type v} {p : Profile}
  {xs : Script Φ α} {a b c : Control α Φ} {n i j : Nat}
  {env : LambdaSSA.Semantics.Env α} {r : Region p Φ}

private def Terminal (xs : Script Φ α) (a : Control α Φ) (n : Nat) : Prop :=
  ∀ b j, ¬ Step (replay xs) a n b j

private theorem unique (h : Run (replay xs) a i b j) (hb : Terminal xs b j)
    (k : Run (replay xs) a i c n) (hc : Terminal xs c n) : b = c := by
  induction h generalizing c n with
  | refl =>
    cases k with
    | refl => rfl
    | head step _ => exact (hb _ _ step).elim
  | head step run ih =>
    cases k with
    | refl => exact (hc _ _ step).elim
    | head other tail =>
      obtain ⟨rfl, rfl⟩ := Step.deterministic deterministic step other
      exact ih hb tail hc

private theorem terminates (endRow : xs n = none) (no : ¬ Forever (replay xs) a n) :
    ∃ b, Run (replay xs) a n b n ∧ Terminal xs b n := by
  by_contra bad
  apply no
  refine segments (fun b i => i = n ∧ Run (replay xs) a n b n) ⟨rfl, .refl⟩ ?_
  rintro b i ⟨eq, k⟩
  subst i
  have step : ∃ c m, Step (replay xs) b n c m := by
    by_contra stop
    exact bad ⟨b, k, fun c m h => stop ⟨c, m, h⟩⟩
  obtain ⟨c, m, h⟩ := step
  cases h with
  | admin h => exact ⟨_, _, _, _, .admin h, .refl, rfl, k.trans (.single (.admin h))⟩
  | instruction h => have := endRow.symm.trans h.1; contradiction

theorem stuck_iff (endRow : xs n = none) :
    (Consumes xs env r n ∧ ¬(execute xs env r).diverges 0 ∧
      (∀ j v, ¬(execute xs env r).returns 0 (j, v) n) ∧ (∀ f x, ¬Offers (replay xs) env r 0 f x n)) ↔
      ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n ∧ Stuck c := by
  simp only [consumes_iff, execute, forever_iff, run_iff, offers_iff]
  constructor
  · rintro ⟨⟨c, path⟩, nd, nr, nq⟩
    obtain ⟨b, tail, stop⟩ := terminates endRow (fun d => nd (d.prepend path))
    have reached := path.trans tail
    exact ⟨b, reached, fun _ h => stop _ _ (.admin h), fun f x k eq => nq f x ⟨k, eq ▸ reached⟩,
      fun j v eq => nr j v (eq ▸ reached)⟩
  · rintro ⟨c, path, na, nq, nr⟩
    have stop : Terminal xs c n := by
      intro _ _ h
      cases h with
      | admin h => exact na _ h
      | instruction => exact nq _ _ _ rfl
    refine ⟨⟨c, path⟩, ?_, ?_, ?_⟩
    · intro d
      obtain ⟨_, _, h, _⟩ := (after_run path d).unfold
      exact stop _ _ h
    · intro j v k
      exact nr j v (unique path stop k (fun _ _ => Step.not_doneRegion))
    · rintro f x ⟨k, reached⟩
      apply nq f x k (unique path stop reached ?_)
      intro _ _ step
      obtain ⟨_, _, h⟩ := step.from_request
      have := endRow.symm.trans h.1
      contradiction

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace
