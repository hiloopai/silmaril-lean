module

public import Silmaril.SSA.SpawnLaws.LockOrder.Defs

public section

namespace Silmaril.SSA.SpawnLaws.LockOrder.Proofs

open _root_.SSA Nom SepAlg Machine

attribute [local instance] Machine.instNominalPUnit

variable {F G : Finset Bool} {a : LockOp Bool} {l : List (LockOp Bool)}
  {X : Type} [Nominal ℕ X] {x : X}

theorem script_support (x : X) (l : List (LockOp Bool)) :
    Supports (↑(supp (𝔸 := ℕ) x) : Set ℕ) (script x l) := by
  intro π hπ
  induction l with
  | nil => rw [script, Tree.smul_ret, smul_eq_of_fixes_supp hπ]
  | cons a l ih =>
    rw [script, Tree.smul_node]
    simp only [ih]
    rfl

theorem enabled (ok : advance F a = some G) :
    machine.step (action a) (state F) = some {Res.mk ∅ (.inl .unit, state G)} := by
  cases a with
  | acq i =>
    by_cases h : i ∈ F
    · simp only [advance, ite_eq_left h, Option.some.injEq] at ok
      subst G
      simp [machine, lockMachine, action, locks, state, lockStep, h]
    · simp [advance, h] at ok
  | rel i =>
    obtain rfl := Option.some.inj ok
    simp [machine, lockMachine, action, locks, state, lockStep]

theorem disabled {i : Bool} (h : i ∉ F) :
    machine.step (action (.acq i)) (state F) = some ∅ := by
  simp [machine, lockMachine, action, locks, state, lockStep, h]

theorem next_step (ok : advance F a = some G) :
    machine.Step (script x (a :: l)) (state F) ∅ (script x l) (state G) :=
  step_node_empty (script_support x (a :: l)) (enabled ok) (Set.mem_singleton _)

theorem step_unique (ok : advance F a = some G)
    {B : Finset ℕ} {c : Tree sig.R X} {w : Heap ℕ × Free Bool}
    (h : machine.Step (script x (a :: l)) (state F) B c w) :
    B = ∅ ∧ c = script x l ∧ w = state G := by
  obtain ⟨b, κ, O, y, e, st, m, sub, _, _, rfl⟩ := h
  rw [script] at e
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  rw [enabled ok] at st
  cases Option.some.inj st
  obtain ⟨q, rfl⟩ := res_eq_empty m sub
  exact ⟨rfl, rfl, congrArg Prod.snd q⟩

theorem script_success (ok : run l F = some G) :
    machine.Exits (script x l) (state F) ∅ x (state G) ∧
      ¬ machine.Blocked (script x l) (state F) := by
  induction l generalizing F with
  | nil =>
    obtain rfl := Option.some.inj ok
    refine ⟨.ret _ _, ?_⟩
    rintro ⟨_, _, a, κ, r, e, _⟩
    cases r with
    | refl => exact Tree.ret_ne_node _ _ _ e
    | step h _ => exact machine.not_step_ret h
  | cons o l ih =>
    cases adv : advance F o with
    | none => simp [run, adv] at ok
    | some H =>
      obtain ⟨ex, nb⟩ := ih (F := H) (by simpa only [run, adv, Option.bind_some] using ok)
      refine ⟨by simpa using Exits.step (next_step adv) ex, ?_⟩
      rintro ⟨_, _, a, κ, r, e, eq⟩
      cases r with
      | refl =>
        rw [script] at e
        obtain rfl := Tree.node_act_inj e
        rw [enabled adv] at eq
        exact Set.singleton_ne_empty _ (Option.some.inj eq)
      | step h t =>
        obtain ⟨_, rfl, rfl⟩ := step_unique adv h
        exact nb ⟨_, _, _, _, t, e, eq⟩

theorem serial_success (i : Bool) :
    machine.Exits (serialPair i) (state {false, true}) ∅ (.unit, .unit) (state {false, true}) ∧
      ¬ machine.Blocked (serialPair i) (state {false, true}) := by
  have eq : serialPair i = script (PUnit.unit, PUnit.unit) (sectionOps i ++ sectionOps (!i)) := by
    simp only [serialPair, critical, sectionOps, List.cons_append, List.nil_append, script,
      Tree.bind_node, Tree.ret_bind]
  rw [eq]
  exact script_success (by cases i <;> decide)

end Silmaril.SSA.SpawnLaws.LockOrder.Proofs
