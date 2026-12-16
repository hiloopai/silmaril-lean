module

public import Silmaril.SSA.SpawnLaws.LockOrder.Defs
import Silmaril.Proofs.SSA.SpawnLaws.LockOrder.Script

public section

namespace Silmaril.SSA.SpawnLaws.LockOrder.Proofs

open _root_.SSA Nom SepAlg Machine

attribute [local instance] Machine.instNominalPUnit

variable {F G : Finset Bool} {a : LockOp Bool} {l : List (LockOp Bool)}
  {X : Type} [Nominal ℕ X] {x : X}

private theorem live (x : PUnit) (a : LockOp Bool) (l : List (LockOp Bool)) :
    ∀ y, script x (a :: l) ≠ Tree.ret y :=
  fun y => (Tree.ret_ne_node y (action a) (fun _ => script x l)).symm

variable {b : LockOp Bool} {r : List (LockOp Bool)}

private theorem choice_support (l r : List (LockOp Bool)) :
    Supports (↑(supp (𝔸 := ℕ) (PUnit.unit : PUnit.{1})) : Set ℕ)
      (sch.inter (script PUnit.unit l) (script PUnit.unit r)) :=
  fun π hπ => by rw [sch.smul_inter, script_support _ _ π hπ, script_support _ _ π hπ]

private theorem first_step (ok : advance F a = some G) {t : Tree sig.R (PUnit × PUnit)}
    {w : Heap ℕ × Free Bool}
    (h : machine.Reaches (sch.inter (script PUnit.unit l) (script PUnit.unit (b :: r))) (state G) t w) :
    machine.Reaches (sch.inter (script PUnit.unit (a :: l)) (script PUnit.unit (b :: r))) (state F) t w := by
  have pick := sch.step_left (live _ a l) (live _ b r) (choice_support _ _) (state F)
  have sup : Supports (↑(supp (𝔸 := ℕ) (PUnit.unit : PUnit.{1})) : Set ℕ)
      (sch.interL (script PUnit.unit (a :: l)) (script PUnit.unit (b :: r))) :=
    fun π hπ => by rw [sch.smul_interL, script_support _ _ π hπ, script_support _ _ π hπ]
  exact .step pick (.step (sch.step_interL (next_step ok) sup (Finset.disjoint_empty_left _)) h)

private theorem second_step (ok : advance F b = some G) {t : Tree sig.R (PUnit × PUnit)}
    {w : Heap ℕ × Free Bool}
    (h : machine.Reaches (sch.inter (script PUnit.unit (a :: l)) (script PUnit.unit r)) (state G) t w) :
    machine.Reaches (sch.inter (script PUnit.unit (a :: l)) (script PUnit.unit (b :: r))) (state F) t w := by
  have pick := sch.step_right (live _ a l) (live _ b r) (choice_support _ _) (state F)
  have sup : Supports (↑(supp (𝔸 := ℕ) (PUnit.unit : PUnit.{1})) : Set ℕ)
      (sch.interR (script PUnit.unit (a :: l)) (script PUnit.unit (b :: r))) :=
    fun π hπ => by rw [sch.smul_interR, script_support _ _ π hπ, script_support _ _ π hπ]
  exact .step pick (.step (sch.step_interR (next_step ok) sup (Finset.disjoint_empty_left _)) h)

private theorem follow {t : Tree sig.R (PUnit × PUnit)} {w : Heap ℕ × Free Bool}
    (h : machine.Reaches (sch.inter (waiting false) (waiting true)) (state ∅) t w) :
    machine.Reaches (sch.inter (critical false) (critical true)) (state {false, true}) t w := by
  apply first_step (G := {true})
  · decide
  apply second_step (G := ∅)
  · decide
  exact h

theorem reach_deadlock :
    machine.Reaches (sch.inter (critical false) (critical true)) (state {false, true})
      (sch.inter (waiting false) (waiting true)) (state ∅) := by
  exact follow (.refl _ _)

theorem both_wait (i : Bool) : machine.step (action (.acq (!i))) (state ∅) = some ∅ :=
  disabled (by simp)

theorem parallel_blocked :
    machine.Blocked (sch.inter (critical false) (critical true)) (state {false, true}) := by
  have go : machine.Reaches (sch.inter (waiting false) (waiting true)) (state ∅)
      (sch.interL (waiting false) (waiting true)) (state ∅) :=
    .step (sch.step_left (live _ _ _) (live _ _ _) (choice_support _ _) _) (.refl _ _)
  have reach := follow go
  unfold waiting at reach
  rw [script, sch.interL_node] at reach
  exact ⟨_, _, _, _, reach, rfl, both_wait false⟩

private theorem exits_after {t u : Tree sig.R X} {w v z : Heap ℕ × Free Bool} {x : X}
    (h : machine.Reaches t w u v) (tail : ∃ B, machine.Exits u v B x z) :
    ∃ B, machine.Exits t w B x z := by
  induction h with
  | refl => exact tail
  | step s _ ih =>
    obtain ⟨_, e⟩ := ih tail
    exact ⟨_, .step s e⟩

theorem exchange_exits :
    ∃ B, machine.Exits (sch.inter (exchange false) (exchange true)) (state ∅)
      B (.unit, .unit) (state ∅) := by
  have h : machine.Reaches (sch.inter (exchange false) (exchange true)) (state ∅)
      (sch.inter (Tree.ret PUnit.unit) (script PUnit.unit [.acq false])) (state {false}) := by
    apply first_step (G := {false})
    · decide
    apply second_step (G := {true, false})
    · decide
    apply first_step (G := {false})
    · decide
    exact .refl _ _
  apply exits_after h
  rw [sch.inter_ret_left]
  simp only [script, Tree.bind_node, Tree.ret_bind]
  exact ⟨∅, (script_success (x := (PUnit.unit, PUnit.unit)) (l := [.acq false])
    (F := {false}) (G := ∅) (by decide)).1⟩

private theorem no_exit_wait {i : Bool} (h : i ∉ F) {B : Finset ℕ} {z : X} {v : Heap ℕ × Free Bool} :
    ¬ machine.Exits (script x (.acq i :: l)) (state F) B z v := by
  intro ex
  rcases ex.inv with ⟨e, _⟩ | ⟨_, _, _, _, ⟨a, κ, O, _, e, eq, mem, _⟩, _⟩
  · exact Tree.ret_ne_node _ _ _ e.symm
  rw [script] at e
  obtain rfl := Tree.node_act_inj e
  rw [disabled h] at eq
  cases Option.some.inj eq
  exact mem

theorem serial_exchange_no_exit (i : Bool) (o : Res ℕ ((PUnit × PUnit) × (Heap ℕ × Free Bool))) :
    ¬ machine.ExitsTo (serialExchange i) (state ∅) o := by
  have e : serialExchange i = script (PUnit.unit, PUnit.unit)
      [.rel i, .acq (!i), .rel (!i), .acq (!!i)] := by
    simp only [serialExchange, exchange, script, Tree.bind_node, Tree.ret_bind]
  rw [e]
  rintro ⟨_, _, _, ex, _⟩
  rcases ex.inv with ⟨eq, _⟩ | ⟨_, _, _, _, h, tail, _⟩
  · exact Tree.ret_ne_node _ _ _ eq.symm
  obtain ⟨_, rfl, rfl⟩ := step_unique (G := {i}) (by cases i <;> decide) h
  exact no_exit_wait (by cases i <;> decide) tail

theorem exchange_out_ne (i : Bool) :
    machine.out (sch.inter (exchange false) (exchange true)) (state ∅) ≠
      machine.out (serialExchange i) (state ∅) := by
  intro eq
  have nf : ¬ machine.Faults (sch.inter (exchange false) (exchange true)) (state ∅) := by
    rintro ⟨_, ⟨_, _⟩, _, _, _, _, fault⟩
    exact lockMachine_step_ne_none (fun _ => Option.some_ne_none _) fault
  obtain ⟨B, h⟩ := exchange_exits
  exact serial_exchange_no_exit i _ ((((out_eq_iff.mp eq).2 nf).1 _).mp ⟨_, _, _, h, rfl⟩)

end Silmaril.SSA.SpawnLaws.LockOrder.Proofs
