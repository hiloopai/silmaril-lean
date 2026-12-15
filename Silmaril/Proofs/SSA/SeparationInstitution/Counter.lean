module

public import Silmaril.SSA.SeparationInstitution.Examples.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Counter

open Silmaril.Logic.Separation.FirstOrder (Store)
open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.SeparationInstitution.Counter
open Silmaril.SSA.SeparationInstitution.MutexLogic

theorem exclusive_slot : heap.sep owns owns = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨_, _, j, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  rcases j 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e

private theorem slot_present {F : Set heap.carrier} {w : Store Nat}
    (hw : w ∈ heap.sep owns F) : w 0 ≠ none := by
  obtain ⟨_, _, j, ⟨a, rfl⟩, _⟩ := hw
  rcases j 0 with ⟨e, _⟩ | ⟨_, e⟩
  · cases e
  · rw [← e]
    exact Option.some_ne_none _

private theorem write_slot {F : Set heap.carrier} {w : Store Nat}
    (hw : w ∈ heap.sep owns F) (n : Nat) :
    Function.update w 0 (some n) ∈ heap.sep owns F := by
  obtain ⟨_, f, j, ⟨a, rfl⟩, hf⟩ := hw
  refine ⟨cell n, f, ?_, ⟨n, rfl⟩, hf⟩
  intro k
  by_cases h : k = 0
  · subst k
    rcases j 0 with ⟨e, _⟩ | ⟨e, _⟩
    · cases e
    · exact .inr ⟨e, rfl⟩
  · simpa only [Function.update_of_ne h, cell, Logic.Separation.FirstOrder.singleton, ite_eq_right h] using j k

theorem increment_triple (I : Bool → Set heap.carrier) :
    increment.Triple I owns (fun _ => owns) := by
  refine ⟨fun _ => owns, le_rfl, fun _ => le_rfl, ?_, ?_⟩
  · intro c s w F hw bad
    rw [heap.sep_assoc] at hw
    exact slot_present hw bad.2
  · intro c s w c' t v F hw e
    cases c <;> cases c' <;> try exact e.elim
    · obtain ⟨_, rfl, rfl⟩ := e
      exact hw
    · obtain ⟨_, rfl, rfl⟩ := e
      rw [heap.sep_assoc] at hw ⊢
      exact write_slot hw _

theorem models_assumptions : ∀ s ∈ assumptions, s.Satisfies model := by
  rintro s (rfl | rfl)
  · exact (exclusive_iff model slot).mpr exclusive_slot
  · exact increment_triple _

theorem derivation : Derives assumptions contract := by
  have he : Derives assumptions (exclusive slot) := .hyp (Or.inl rfl)
  have hb : Derives assumptions (judgment (bank slot) slot inc slot) := .hyp (Or.inr rfl)
  have thread := he.critical (hb.frame .emp)
  refine Derives.consequence ?_ (thread.forkJoin thread) ?_
  · exact .base (fun M _ => (M.resource.emp_sep _).symm.subset)
  · exact .base (fun M _ => (M.resource.emp_sep _).subset)

theorem locked_triple : locked.Triple (Mutex.bank heap owns) {heap.unit} (fun _ => {heap.unit}) := by
  have eq : (fun b => (bank slot b).denote model.base) = Mutex.bank heap owns := bank_denote model slot
  rw [← eq]
  exact derivation.sound model models_assumptions

theorem unguarded_fails : ¬ (judgment (bank slot) .emp inc .emp).Satisfies model := by
  intro h
  have empty : heap.unit ∈ heap.sep (heap.sep {heap.unit} {heap.unit}) {heap.unit} := by
    rw [heap.emp_sep, heap.emp_sep]
    rfl
  change increment.Triple _ _ _ at h
  have nofault := (h.sound (s := true) empty .refl).1
  exact nofault ⟨(by intro e; cases e), rfl⟩

private theorem change_cell (n m : Nat) : cell n = Function.update (cell m) 0 (some n) := by
  funext k
  by_cases h : k = 0
  · subst k; rfl
  · simp only [Function.update_of_ne h, cell, Logic.Separation.FirstOrder.singleton, ite_eq_right h]

/-- Both reads precede both writes. -/
theorem lost_update (n : Nat) :
    unlocked.Reaches (unlocked.start, false, cell n) ((.done, .done), false, cell (n + 1)) := by
  refine Relation.ReflTransGen.head (b := ((.write n, .read), false, cell n)) ?_ ?_
  · exact .inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  refine Relation.ReflTransGen.head (b := ((.write n, .write n), false, cell n)) ?_ ?_
  · exact .inr ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  refine Relation.ReflTransGen.head (b := ((.done, .write n), false, cell (n + 1))) ?_ ?_
  · exact .inl ⟨⟨Option.some_ne_none _, rfl, change_cell _ _⟩, rfl⟩
  exact .single (.inr ⟨⟨Option.some_ne_none _, rfl, change_cell _ _⟩, rfl⟩)

private theorem one_run (n : Nat) :
    guarded.Reaches (guarded.start, false, cell n) (finished, false, cell (n + 1)) := by
  refine Relation.ReflTransGen.head (b := (.inl true, true, cell n)) ?_ ?_
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine Relation.ReflTransGen.head (b := (.inr (.inl .read), true, cell n)) ?_ ?_
  · exact ⟨rfl, rfl, rfl, rfl⟩
  refine Relation.ReflTransGen.head (b := (.inr (.inl (.write n)), true, cell n)) ?_ ?_
  · exact ⟨rfl, rfl, rfl⟩
  refine Relation.ReflTransGen.head (b := (.inr (.inl .done), true, cell (n + 1))) ?_ ?_
  · exact ⟨Option.some_ne_none _, rfl, change_cell _ _⟩
  refine Relation.ReflTransGen.head (b := (.inr (.inr false), true, cell (n + 1))) ?_ ?_
  · exact ⟨rfl, rfl, rfl, rfl⟩
  exact .single ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem locked_run (n : Nat) :
    locked.Reaches (locked.start, false, cell n) ((finished, finished), false, cell (n + 2)) := by
  have left : ∀ {a b}, guarded.Reaches a b →
      locked.Reaches ((a.1, guarded.start), a.2) ((b.1, guarded.start), b.2) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (.inl ⟨e, rfl⟩)
  have right : ∀ {a b}, guarded.Reaches a b →
      locked.Reaches ((finished, a.1), a.2) ((finished, b.1), b.2) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (.inr ⟨e, rfl⟩)
  exact (left (one_run n)).trans (right (one_run (n + 1)))

/-- The seven phases of one critical section. -/
private def Phase (n : Nat) (a : guarded.Control) (s : Bool) (w : Store Nat) : Prop :=
  match a with
  | .inl false => s = false ∧ w = cell n
  | .inl true | .inr (.inl .read) => s = true ∧ w = cell n
  | .inr (.inl (.write k)) => s = true ∧ w = cell n ∧ k = n
  | .inr (.inl .done) | .inr (.inr false) => s = true ∧ w = cell (n + 1)
  | .inr (.inr true) => s = false ∧ w = cell (n + 1)

private theorem phase_step {n a s w a' t v} (ha : Phase n a s w)
    (e : guarded.step a s w a' t v) : Phase n a' t v := by
  rcases a with (b | (c | d)) <;> rcases a' with (b' | (c' | d'))
  · obtain ⟨rfl, rfl, _, rfl, rfl⟩ := e
    exact ⟨rfl, ha.2⟩
  · obtain ⟨rfl, eq, rfl, rfl⟩ := e
    cases eq
    exact ha
  · cases e.2.1
  · exact e.elim
  · cases c <;> cases c' <;> try exact e.elim
    · obtain ⟨hval, rfl, rfl⟩ := e
      exact ⟨ha.1, ha.2, Option.some.inj (hval.symm.trans (congrFun ha.2 0))⟩
    · obtain ⟨_, rfl, rfl⟩ := e
      obtain ⟨hs, rfl, rfl⟩ := ha
      exact ⟨hs, (change_cell _ _).symm⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ha
  · exact e.elim
  · exact e.elim
  · obtain ⟨rfl, rfl, _, rfl, rfl⟩ := e
    exact ⟨rfl, ha.2⟩

private theorem phase_free {n a w} (ha : Phase n a false w) :
    (a = guarded.start ∧ w = cell n) ∨ (a = finished ∧ w = cell (n + 1)) := by
  rcases a with (b | (c | d))
  · cases b
    · exact .inl ⟨rfl, ha.2⟩
    · cases ha.1
  · cases c <;> cases ha.1
  · cases d
    · cases ha.1
    · exact .inr ⟨rfl, ha.2⟩

private theorem start_free {s w a' t v} (e : guarded.step guarded.start s w a' t v) :
    s = false := by
  cases a' with
  | inl => exact e.2.2.1
  | inr => cases e.1

private theorem finished_stops {s w a' t v} (e : guarded.step finished s w a' t v) : False := by
  rcases a' with (b | (c | d))
  · exact e
  · exact e
  · cases e.1

/-- One of the threads has not yet entered or has already left. -/
private def Active (n : Nat) (a b : guarded.Control) (s : Bool) (w : Store Nat) : Prop :=
  (b = guarded.start ∧ Phase n a s w) ∨ (b = finished ∧ Phase (n + 1) a s w)

private theorem active_step {n a b s w a' t v}
    (h : Active n a b s w ∨ Active n b a s w) (e : guarded.step a s w a' t v) :
    Active n a' b t v := by
  rcases h with ((⟨hb, ha⟩ | ⟨hb, ha⟩) | (⟨rfl, hb⟩ | ⟨rfl, _⟩))
  · exact .inl ⟨hb, phase_step ha e⟩
  · exact .inr ⟨hb, phase_step ha e⟩
  · obtain rfl := start_free e
    rcases phase_free hb with ⟨h, hv⟩ | ⟨h, hv⟩
    · exact .inl ⟨h, phase_step (a := guarded.start) ⟨rfl, hv⟩ e⟩
    · exact .inr ⟨h, phase_step (a := guarded.start) ⟨rfl, hv⟩ e⟩
  · exact (finished_stops e).elim

private theorem exits_finished {a} (h : guarded.exits a ()) : a = finished := by
  rcases a with (b | (c | d))
  · exact h.elim
  · exact h.elim
  · cases h; rfl

theorem locked_exits {n : Nat} {z : locked.Config}
    (h : locked.Reaches (locked.start, false, cell n) z) (he : locked.exits z.1 ()) :
    z.2 = (false, cell (n + 2)) := by
  have inv : Active n z.1.1 z.1.2 z.2.1 z.2.2 ∨ Active n z.1.2 z.1.1 z.2.1 z.2.2 := by
    clear he
    induction h with
    | refl => exact .inl (.inl ⟨rfl, rfl, rfl⟩)
    | tail _ e ih =>
      rcases e with ⟨e, eq⟩ | ⟨e, eq⟩
      · exact .inl (eq.symm ▸ active_step ih e)
      · exact .inr (eq.symm ▸ active_step ih.symm e)
  rw [exits_finished he.1, exits_finished he.2] at inv
  rcases inv.elim id id with ⟨e, _⟩ | ⟨_, hs, hw⟩
  · cases e
  · exact Prod.ext hs hw

end Silmaril.Proofs.SSA.SeparationInstitution.Counter
