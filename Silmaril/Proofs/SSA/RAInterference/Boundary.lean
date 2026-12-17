module

public import Silmaril.SSA.RAInterference.Boundary.Defs
import Silmaril.Proofs.SSA.RAInterference.Necessity
import Silmaril.Proofs.SSA.RAInterference.Sufficiency
import Mathlib.Tactic.NormNum

/-! A repeated load across a release separates exact refinement from concrete inclusion. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RAInterference.Boundary RARelease.Boundary

private theorem unput {i : Fin n} {v : V} (r : Run (.put i v p) μ a ρ w x) :
    ∃ m, m.loc = i ∧ m.val = v ∧ Publishes μ a m ∧ Run p (extend μ m) m.view ρ w x := by
  cases r with
  | put m wr tail => exact ⟨m, rfl, rfl, wr, tail⟩

theorem reuse {i j : Fin n} (ne : i ≠ j) (k : V → Prog n V X) :
    Matches (.get i fun y => .put j y (k y)) (.get i fun y => .put j y (.get i k)) := by
  intro μ a ρ w x _ _ r
  cases r with
  | get rd rest =>
    obtain ⟨d, hit, key, rfl, can, rfl⟩ := load_eval rd
    obtain ⟨m, loc, value, wr, tail⟩ := unput rest
    have bound : a ⊔ d.view ≤ m.view := by
      intro l
      by_cases eq : l = m.loc
      · subst l; exact wr.advance.le
      · rw [wr.update, Function.update_of_ne eq]
    have again : Eval (extend μ m) (.load i) m.view m.view d.val := by
      refine .ask d (old_mem hit) key ?_ ?_
      · rw [wr.update, loc, Function.update_of_ne ne]
        exact max_le can (by simp [Msg.time, key])
      · rw [sup_eq_left.mpr (le_sup_right.trans bound)]; exact .ret
    apply Run.get rd
    rw [← loc, ← value]
    exact .put m wr (.get again tail)

private theorem start : Down opening (base 0).view := by
  intro i
  refine ⟨base i, ?_, rfl, rfl, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [opening]

private theorem open_valid : ValidMem opening := by
  refine ⟨⟨base 0, by simp [opening]⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [opening, base, Msg.time]
  · simp [opening, base]
  · intro m hit
    simp only [opening, Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl <;> exact start
  · intro m path
    have hit : m ∈ opening := by
      cases path with
      | single e => exact e.1
      | tail _ e => exact e.2.1
    simp only [opening, Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl <;> simp [opening, base, Msg.time]

private theorem adds : Publishes heap high.view sent := by
  apply (publishes_iff heap_valid (heap_valid.causal high (by simp [heap]))).mpr
  refine ⟨by norm_num [sent, Msg.time], by norm_num [high, sent, Msg.time], ?_, ?_⟩
  · funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [sent, high, Msg.time]
  · simp [heap, base, high, sent, Msg.time]

theorem cached : cache.concrete interrupted false := by
  have inc : opening ⊆ heap := by simp [opening, heap, Finset.insert_subset_iff]
  have placed : Placed interrupted.last false cache interrupted.first interrupted.steps := by
    refine .get (base 0) (by simp [opening]) le_rfl
      (.skip (.put sent adds.new ?_ (.skip (.done le_rfl))))
    intro i; simp [interrupted, base, sent]
  refine concrete_iff.mpr ⟨valid placed ?_ ?_ ?_ ?_, placed⟩
  · simpa [interrupted] using And.intro open_valid (And.intro heap_valid adds.valid)
  · simpa [interrupted] using inc
  · simpa [interrupted] using And.intro start (more inc start)
  · exact ⟨(heap, extend heap sent), by simp, adds.valid.causal sent new_mem⟩

-- A release anywhere on this trace must be the distinguished fresh message.
private def Accepts (p : Prog 2 Bool Bool) (a : View 2) : Prop :=
  match p with
  | .ret b => b = false
  | .get i k => ∃ d ∈ extend heap sent, d.loc = i ∧ a i ≤ d.time ∧ Accepts (k d.val) (a ⊔ d.view)
  | .put _ _ k => Accepts k sent.view

private theorem accepts {p : Prog 2 Bool Bool} {w a xs} (l : Placed w false p a xs)
    (mem : ∀ s ∈ xs, s.2 ⊆ extend heap sent ∧ ∀ d ∈ s.2, d ∉ s.1 → d = sent) :
    Accepts p a := by
  induction l with
  | done => rfl
  | skip _ ih => exact ih (fun s hs => mem s (.tail _ hs))
  | get m hit can t ih => exact ⟨m, (mem _ (.head _)).1 (grows t hit), rfl, can, ih mem⟩
  | put m new _ t ih =>
    have eq := (mem _ (.head _)).2 m (grows t new_mem) new
    subst m
    apply ih
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨(mem _ (.head _)).1, fun d hit no =>
        (mem _ (.head _)).2 d hit (fun h => no (old_mem h))⟩
    · exact mem s (.tail _ hs)

theorem excluded : ¬ reload.concrete interrupted false := by
  intro tr
  have h := accepts (placed_of_concrete tr).2 (by
    intro s hs
    simp only [interrupted, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨by simp [opening, heap, extend, Finset.insert_subset_iff],
        fun _ yes no => (no yes).elim⟩
    · exact ⟨le_rfl, fun _ yes no => (mem_add.mp yes).resolve_right no⟩)
  obtain ⟨_, _, _, _, d, hd, key, time, val⟩ := h
  simp only [mem_add, heap, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num [sent, base, high, Msg.time, Accepts] at *

end SSA.RAInterference.Proofs
