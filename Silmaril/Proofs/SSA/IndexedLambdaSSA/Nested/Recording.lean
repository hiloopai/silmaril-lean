module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Traces
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Machine
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Replay

/-! # Recording successful prefixes and classifying infinite executions -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption
open Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.SSA.IndexedLambdaSSA.Nested.Trace

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {I : Φ → Value α → σ → Value α → σ → Prop}
  {a b : Control α Φ} {s t : σ}

private theorem shift {xs : List (Exchange Φ α)} (e : Exchange Φ α) {i j : Nat}
    (run : Run (replay (finite xs)) a i b j) : Run (replay (finite (e :: xs))) a (i + 1) b (j + 1) := by
  induction run with
  | refl => exact .refl
  | head step _ ih =>
    cases step with
    | admin h => exact .head (.admin h) ih
    | instruction h =>
      obtain ⟨row, rfl⟩ := h
      exact .head (.instruction ⟨by simpa [finite] using row, rfl⟩) ih

theorem record_run (run : Run I a s b t) :
    ∃ (xs : List (Exchange Φ α)) (m : Nat → σ), m 0 = s ∧ m xs.length = t ∧
      Admits I (finite xs) m ∧ Run (replay (finite xs)) a 0 b xs.length := by
  induction run with
  | refl => exact ⟨[], fun _ => _, rfl, rfl, by simp [Admits, finite], .refl⟩
  | @head a b c s t z step _ ih =>
    obtain ⟨xs, m, hm, ht, ok, path⟩ := ih
    cases step with
    | admin h => exact ⟨xs, m, hm, ht, ok, .head (.admin h) path⟩
    | @instruction f x y k _ _ call =>
      let e : Exchange Φ α := ⟨f, x, y⟩
      refine ⟨e :: xs, fun i => Nat.casesOn i s m, rfl, ht, ?_, .head (.instruction ⟨rfl, rfl⟩) (shift e path)⟩
      intro i d row
      cases i with
      | zero =>
        have eq : e = d := Option.some.inj row
        subst d
        change I f x s y (m 0)
        exact hm.symm ▸ call
      | succ i => exact ok i d (by simpa [finite] using row)

private abbrev Quiet (a b : Control α Φ) := Relation.ReflTransGen Admin a b

private theorem quiet_run (h : Quiet a b) : Run I a s b s := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (.single (.admin step))

/-- Without a silent infinite tail some finite sequence of admin steps
leads to a successful response that still permits infinite execution. -/
private theorem next_call (d : Forever I a s) (no : ¬ Spins a) :
    ∃ (e : Exchange Φ α), ∃ k t, Quiet a (.request e.op e.arg k) ∧
      I e.op e.arg s e.reply t ∧ Forever I (.value e.reply k) t := by
  by_contra bad
  apply no
  apply (spins_iff (xs := finite []) (n := 0) rfl).mp
  refine segments (fun b _ => Quiet a b ∧ Forever I b s) ⟨.refl, d⟩ ?_
  rintro b n ⟨reached, h⟩
  obtain ⟨_, _, step, tail⟩ := h.unfold
  cases step with
  | admin h => exact ⟨_, _, _, _, .admin h, .refl, reached.tail h, tail⟩
  | instruction h => exact (bad ⟨⟨_, _, _⟩, _, _, reached, h, tail⟩).elim

private theorem record_infinite (d : Forever I a s) (no : ¬ ∃ b t, Run I a s b t ∧ Spins b) :
    ∃ (xs : Nat → Exchange Φ α) (m : Nat → σ), m 0 = s ∧ Admits I (infinite xs) m ∧
      Productive (infinite xs) a := by
  let A := {z : Control α Φ × σ // Run I a s z.1 z.2 ∧ Forever I z.1 z.2}
  have next (z : A) : ∃ (e : Exchange Φ α) (y : A), ∃ k, Quiet z.val.1 (.request e.op e.arg k) ∧
      I e.op e.arg z.val.2 e.reply y.val.2 ∧ y.val.1 = .value e.reply k := by
    obtain ⟨e, k, t, q, call, rest⟩ := next_call z.property.2 (fun h => no ⟨_, _, z.property.1, h⟩)
    have reached := z.property.1.trans ((quiet_run q).trans (.single (.instruction call)))
    exact ⟨e, ⟨(_, t), reached, rest⟩, k, q, call, rfl⟩
  choose event advance cont quiet call target using next
  let seq : Nat → A := Nat.rec ⟨(a, s), .refl, d⟩ (fun _ z => advance z)
  let xs := event ∘ seq
  let m := fun i => (seq i).val.2
  have ok : Admits I (infinite xs) m := by
    intro i e row
    have eq : xs i = e := Option.some.inj row
    subst e
    exact call (seq i)
  have reaches (i : Nat) : Run (replay (infinite xs)) a 0 (seq i).val.1 i := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      change Run _ _ _ (advance (seq i)).val.1 _
      rw [target]
      exact ih.trans ((quiet_run (quiet _)).trans (.single (.instruction ⟨rfl, rfl⟩)))
  exact ⟨xs, m, rfl, ok, productive_of_reaches fun n => ⟨_, reaches n⟩⟩

theorem record_forever (d : Forever I a s) :
    (∃ (xs : List (Exchange Φ α)) (m : Nat → σ), ∃ b, m 0 = s ∧ Admits I (finite xs) m ∧
      Run (replay (finite xs)) a 0 b xs.length ∧ Spins b) ∨
    (∃ (xs : Nat → Exchange Φ α) (m : Nat → σ), m 0 = s ∧ Admits I (infinite xs) m ∧
      Productive (infinite xs) a) := by
  by_cases h : ∃ b t, Run I a s b t ∧ Spins b
  · obtain ⟨b, _, path, spin⟩ := h
    obtain ⟨xs, m, hm, _, ok, run⟩ := record_run path
    exact .inl ⟨xs, m, b, hm, ok, run, spin⟩
  · exact .inr (record_infinite d h)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Trace
