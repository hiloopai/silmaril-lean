module

public import Silmaril.Computability.CounterMachine.Two.Defs
public import Silmaril.Proofs.Computability.CounterMachine.Run

public section

namespace Silmaril.Proofs.Computability.CounterMachine.Two

open Silmaril.Computability.CounterMachine

variable {Q : Type}

/-! ## Counter contents on `Fin 2` -/

@[simp] theorem counters_zero (a b : Nat) : Two.counters a b 0 = a := rfl

@[simp] theorem counters_one (a b : Nat) : Two.counters a b 1 = b := rfl

theorem update_counters_zero (a b v : Nat) :
    Function.update (Two.counters a b) 0 v = Two.counters v b := by
  funext r
  match r with
  | 0 => simp
  | 1 => simp

theorem update_counters_one (a b v : Nat) :
    Function.update (Two.counters a b) 1 v = Two.counters a v := by
  funext r
  match r with
  | 0 => simp
  | 1 => simp

theorem counters_eq (contents : Fin 2 → Nat) :
    Two.counters (contents 0) (contents 1) = contents := by
  funext r
  match r with
  | 0 => rfl
  | 1 => rfl

/-! ## The embedding is a bijection -/

theorem ofGeneral_toGeneral_instruction (i : Two.Instruction Q) :
    Two.Instruction.ofGeneral i.toGeneral = i := by
  cases i <;> rfl

theorem toGeneral_ofGeneral_instruction (i : Instruction Q 2) :
    (Two.Instruction.ofGeneral i).toGeneral = i := by
  match i with
  | .inc r target =>
    match r with
    | 0 => rfl
    | 1 => rfl
  | .decOrJump r positive zero =>
    match r with
    | 0 => rfl
    | 1 => rfl
  | .halt => rfl

theorem ofGeneral_toGeneral (m : Two.Machine Q) : Two.Machine.ofGeneral m.toGeneral = m := by
  obtain ⟨start, transition⟩ := m
  simp only [Two.Machine.toGeneral, Two.Machine.ofGeneral, Two.Machine.mk.injEq, true_and]
  funext q
  exact ofGeneral_toGeneral_instruction (transition q)

theorem toGeneral_ofGeneral (m : Machine Q 2) : (Two.Machine.ofGeneral m).toGeneral = m := by
  obtain ⟨start, transition⟩ := m
  simp only [Two.Machine.toGeneral, Two.Machine.ofGeneral, Machine.mk.injEq, true_and]
  funext q
  exact toGeneral_ofGeneral_instruction (transition q)

theorem ofGeneral_toGeneral_config (c : Two.Config Q) :
    Two.Config.ofGeneral c.toGeneral = c := by
  obtain ⟨state, a, b⟩ := c
  rfl

theorem toGeneral_ofGeneral_config (c : Config Q 2) :
    (Two.Config.ofGeneral c).toGeneral = c := by
  obtain ⟨state, contents⟩ := c
  simp [Two.Config.ofGeneral, Two.Config.toGeneral, counters_eq]

theorem toGeneral_config_injective :
    Function.Injective (Two.Config.toGeneral (Q := Q)) := by
  intro c d h
  rw [← ofGeneral_toGeneral_config c, ← ofGeneral_toGeneral_config d, h]

/-! ## The step functions agree -/

/-- The bridge: one instruction of the two-counter machine is one instruction of its
image in the `k = 2` model. Every run notion follows from this by the simulation
transfer theorems of `Run`. -/
theorem step_toGeneral (m : Two.Machine Q) (c : Two.Config Q) :
    m.toGeneral.step c.toGeneral = (m.step c).map Two.Config.toGeneral := by
  cases hi : m.transition c.state with
  | incA target =>
    simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
      Two.Instruction.toGeneral, hi, update_counters_zero]
  | incB target =>
    simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
      Two.Instruction.toGeneral, hi, update_counters_one]
  | decAOrJump positive zero =>
    cases hv : c.a with
    | zero =>
      simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
        Two.Instruction.toGeneral, hi, hv]
    | succ v =>
      simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
        Two.Instruction.toGeneral, hi, hv, update_counters_zero]
  | decBOrJump positive zero =>
    cases hv : c.b with
    | zero =>
      simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
        Two.Instruction.toGeneral, hi, hv]
    | succ v =>
      simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
        Two.Instruction.toGeneral, hi, hv, update_counters_one]
  | halt =>
    simp [Machine.step, Two.Machine.step, Two.Machine.toGeneral, Two.Config.toGeneral,
      Two.Instruction.toGeneral, hi]

theorem step_ofGeneral (m : Machine Q 2) (c : Config Q 2) :
    m.step c
      = ((Two.Machine.ofGeneral m).step (Two.Config.ofGeneral c)).map Two.Config.toGeneral := by
  have h := step_toGeneral (Two.Machine.ofGeneral m) (Two.Config.ofGeneral c)
  rw [toGeneral_ofGeneral, toGeneral_ofGeneral_config] at h
  exact h

/-! ## Every run notion transfers -/

theorem runFor_toGeneral (m : Two.Machine Q) (fuel : Nat) (c : Two.Config Q) :
    m.toGeneral.runFor fuel c.toGeneral
      = (m.runFor fuel c).map Two.Config.toGeneral :=
  runFor_map (step_toGeneral m) fuel c

theorem runFrom_toGeneral (m : Two.Machine Q) (n : Nat) (c : Two.Config Q) :
    m.toGeneral.runFrom n c.toGeneral = (m.runFrom n c).map Two.Config.toGeneral :=
  iterate_map (step_toGeneral m) n c

theorem firstHaltFrom_toGeneral (m : Two.Machine Q) (c : Two.Config Q) (n : Nat) :
    m.toGeneral.FirstHaltFrom c.toGeneral n ↔ m.FirstHaltFrom c n :=
  firstHalt_map (step_toGeneral m) c n

theorem haltWithinFrom_toGeneral (m : Two.Machine Q) (fuel : Nat) (c : Two.Config Q) :
    m.toGeneral.haltWithinFrom fuel c.toGeneral = m.haltWithinFrom fuel c :=
  haltWithin_map (step_toGeneral m) fuel c

theorem haltTimeFrom_toGeneral (m : Two.Machine Q) (c : Two.Config Q) :
    m.toGeneral.haltTimeFrom c.toGeneral = m.haltTimeFrom c :=
  haltTime_map (step_toGeneral m) c

theorem haltsWithFrom_toGeneral (m : Two.Machine Q) (c last : Two.Config Q) :
    m.toGeneral.HaltsWithFrom c.toGeneral last.toGeneral ↔ m.HaltsWithFrom c last :=
  haltsWith_map (step_toGeneral m) toGeneral_config_injective c last

theorem initial_toGeneral (m : Two.Machine Q) (a b : Nat) :
    m.toGeneral.initial (Two.counters a b) = (m.initial a b).toGeneral := rfl

theorem firstHalt_toGeneral (m : Two.Machine Q) (a b n : Nat) :
    m.toGeneral.FirstHalt (Two.counters a b) n ↔ m.FirstHalt a b n := by
  rw [Machine.FirstHalt, initial_toGeneral, firstHaltFrom_toGeneral]
  rfl

theorem haltWithin_toGeneral (m : Two.Machine Q) (a b fuel : Nat) :
    m.toGeneral.haltWithin (Two.counters a b) fuel = m.haltWithin a b fuel := by
  rw [Machine.haltWithin, initial_toGeneral, haltWithinFrom_toGeneral]
  rfl

theorem haltTime_toGeneral (m : Two.Machine Q) (a b : Nat) :
    m.toGeneral.haltTime (Two.counters a b) = m.haltTime a b := by
  rw [Machine.haltTime, initial_toGeneral, haltTimeFrom_toGeneral]
  rfl

/-- The reverse reading: the behaviour of a `k = 2` machine is the behaviour of a
two-counter machine. Nothing is lost by specializing. -/
theorem firstHaltFrom_ofGeneral (m : Machine Q 2) (c : Config Q 2) (n : Nat) :
    m.FirstHaltFrom c n ↔ (Two.Machine.ofGeneral m).FirstHaltFrom (Two.Config.ofGeneral c) n := by
  have h := firstHaltFrom_toGeneral (Two.Machine.ofGeneral m) (Two.Config.ofGeneral c) n
  rw [toGeneral_ofGeneral, toGeneral_ofGeneral_config] at h
  exact h

theorem haltTimeFrom_ofGeneral (m : Machine Q 2) (c : Config Q 2) :
    m.haltTimeFrom c = (Two.Machine.ofGeneral m).haltTimeFrom (Two.Config.ofGeneral c) := by
  have h := haltTimeFrom_toGeneral (Two.Machine.ofGeneral m) (Two.Config.ofGeneral c)
  rw [toGeneral_ofGeneral, toGeneral_ofGeneral_config] at h
  exact h

end Silmaril.Proofs.Computability.CounterMachine.Two
