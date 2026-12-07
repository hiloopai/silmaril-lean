module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition.Proofs

open ExactRf.Semantics (Value evalWith)

private theorem mapM_bind {α β γ : Type} (xs : List α) (f : α → Option β) (g : β → Option γ) :
    (xs.mapM f >>= fun ys => ys.mapM g) = xs.mapM (fun x => f x >>= g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, ← ih]
    cases f x with
    | none => rfl
    | some b =>
      cases xs.mapM f with
      | none => cases hg : g b <;> simp [Bind.bind, Option.bind, hg]
      | some ys =>
        cases hg : g b <;> cases hy : ys.mapM g <;>
          simp [List.mapM_cons, Bind.bind, Option.bind, Pure.pure, hg, hy]

private theorem eval_conj {a : MemoryAssertions.Capture} {it : Iteration}
    (l : Layout a it) (t : Admission.Table) :
    evalWith (Admission.strictAlgebra t) a 55 it.blockInput.term =
      (l.factors.mapM (factor a t)).map (fun bs => .bool (bs.all id)) := by
  rw [evalWith, l.positive.term_at]
  simp only [Bind.bind, Option.bind, l.positive.decl_at, l.positive.result, l.positive.operator]
  unfold factor
  have h := mapM_bind l.factors (evalWith (Admission.strictAlgebra t) a 54) Value.asBool
  change (_ = (l.factors.mapM (fun i => evalWith (Admission.strictAlgebra t) a 54 i >>= Value.asBool)).map _)
  rw [← h]
  cases l.factors.mapM (evalWith (Admission.strictAlgebra t) a 54) with
  | none => rfl
  | some xs =>
    change Admission.strictAlgebra t "and" l.positive.decl.name .bool xs = _
    simp [Admission.strictAlgebra, ReturnJoin.apply, CatSource.Semantics.apply, ExactRf.Semantics.apply]

theorem eval_installed {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it) (t : Admission.Table) :
    Admission.strict t a it.blocker.term =
      (l.factors.mapM (factor a t)).map (fun bs => .bool (!(bs.all id))) := by
  unfold Admission.strict
  rw [evalWith, l.installed.term_at]
  simp only [Bind.bind, Option.bind, l.installed.decl_at, l.installed.result, l.installed.operator, List.mapM_cons]
  rw [eval_conj l t]
  cases l.factors.mapM (factor a t) <;> rfl

private theorem false_factor (xs : List Nat) (f : Nat → Option Bool) (bs : List Bool)
    (h : xs.mapM f = some bs) (hn : bs.all id = false) : ∃ i ∈ xs, f i = some false := by
  induction xs generalizing bs with
  | nil => cases h; contradiction
  | cons i xs ih =>
    cases hi : f i <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons, hi, ht, Bind.bind, Option.bind, Pure.pure] at h
    next b ys =>
      subst bs
      cases b
      · exact ⟨i, List.mem_cons_self, hi⟩
      · obtain ⟨j, hj, hj'⟩ := ih ys ht hn
        exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩

theorem loses_factor {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it) (t : Admission.Table)
    (h : Admission.strict t a it.blocker.term = some (.bool true)) :
    ∃ i ∈ l.factors, factor a t i = some false := by
  rw [eval_installed l t] at h
  cases hv : l.factors.mapM (factor a t) with
  | none => simp [hv] at h
  | some bs =>
    exact false_factor _ _ _ hv (by simpa [hv] using h)

private theorem all_factors {xs : List Nat} {f : Nat → Option Bool} {bs : List Bool}
    (h : xs.mapM f = some bs) (ha : bs.all id = true) : ∀ i ∈ xs, f i = some true := by
  induction xs generalizing bs with
  | nil => simp
  | cons i xs ih =>
    cases hi : f i <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons, hi, ht, Bind.bind, Option.bind, Pure.pure] at h
    next b ys =>
      subst bs
      obtain ⟨hb, hy⟩ := Bool.and_eq_true_iff.mp ha
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi.trans (congrArg some hb)
      · exact ih ht hy j hj

theorem changes_factor {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it)
    (old next : Admission.Table) (ho : Admission.strict old a it.blocker.term = some (.bool false))
    (hn : Admission.strict next a it.blocker.term = some (.bool true)) :
    ∃ i ∈ l.factors, factor a old i = some true ∧ factor a next i = some false := by
  obtain ⟨i, hi, hfalse⟩ := loses_factor l next hn
  rw [eval_installed l old] at ho
  cases hv : l.factors.mapM (factor a old) with
  | none => simp [hv] at ho
  | some bs => exact ⟨i, hi, all_factors hv (by simpa [hv] using ho) i hi, hfalse⟩

private theorem queue_of_iter {c : Capture} {n : Nat} {q : List Nat} {it : Iteration}
    (h : iterCheck c n q it = true) : it.beforeBlock = q := by
  simp only [iterCheck, Bool.and_eq_true, beq_iff_eq] at h
  grind

private theorem history_next (c : Capture) (pre : List Iteration) (old next : Iteration)
    (post : List Iteration) (n : Nat) (q : List Nat)
    (h : historyCheck c n q (pre ++ old :: next :: post) = true) :
    next.beforeBlock = old.beforeBlock ++ [old.blocker.identity] := by
  induction pre generalizing n q with
  | nil =>
    simp only [List.nil_append, historyCheck, Bool.and_eq_true] at h
    rw [queue_of_iter h.1]
    exact queue_of_iter h.2.1
  | cons a pre ih =>
    simp only [List.cons_append, historyCheck, Bool.and_eq_true] at h
    exact ih _ _ h.2

theorem next_queue (c : Capture) (pre : List Iteration) (old next : Iteration) (post : List Iteration)
    (hc : check c = true) (h : c.iterations = pre ++ old :: next :: post) :
    next.beforeBlock = old.beforeBlock ++ [old.blocker.identity] := by
  have hh : historyCheck c 0 c.ids c.iterations = true := (Bool.and_eq_true_iff.mp hc).2
  rw [h] at hh
  exact history_next c pre old next post 0 c.ids hh

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition.Proofs
