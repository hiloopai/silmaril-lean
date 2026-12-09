module

public import Silmaril.Computability.CounterMachine.Defs
import Silmaril.Proofs.Computability.CounterMachine.Model

public section

namespace Silmaril.Computability.CounterMachine

/-! ## The run algebra of a partial step function -/

namespace Dynamics

variable {σ τ : Type} {step : σ → Option σ}

@[simp] theorem iterate_zero (c : σ) : iterate step 0 c = some c := rfl

theorem iterate_succ (n : Nat) (c : σ) :
    iterate step (n + 1) c = (step c).bind (iterate step n) := rfl

theorem iterate_add (i j : Nat) (c : σ) :
    iterate step (i + j) c = (iterate step i c).bind (iterate step j) :=
  Proofs.Computability.CounterMachine.iterate_add i j c

theorem iterate_succ_last (n : Nat) (c : σ) :
    iterate step (n + 1) c = (iterate step n c).bind step :=
  Proofs.Computability.CounterMachine.iterate_succ_last n c

theorem iterate_none_of_le {i j : Nat} {c : σ} (hle : i ≤ j) (h : iterate step i c = none) :
    iterate step j c = none :=
  Proofs.Computability.CounterMachine.iterate_none_of_le hle h

theorem iterate_eq_none_of_lt {c last : σ} {n j : Nat}
    (hStop : step last = none) (hRun : iterate step n c = some last) (hlt : n < j) :
    iterate step j c = none :=
  Proofs.Computability.CounterMachine.iterate_eq_none_of_lt hStop hRun hlt

theorem firstHalt_iff_first_none (c : σ) (n : Nat) :
    FirstHalt step c n ↔ iterate step n c = none ∧ ∀ i < n, iterate step i c ≠ none :=
  Proofs.Computability.CounterMachine.firstHalt_iff_first_none c n

@[simp] theorem mem_haltTime_iff (c : σ) (n : Nat) :
    n ∈ haltTime step c ↔ FirstHalt step c n :=
  Proofs.Computability.CounterMachine.mem_haltTime_iff c n

theorem firstHalt_unique {c : σ} {i j : Nat}
    (hi : FirstHalt step c i) (hj : FirstHalt step c j) : i = j :=
  Proofs.Computability.CounterMachine.firstHalt_unique hi hj

theorem haltTime_dom_iff (c : σ) : (haltTime step c).Dom ↔ ∃ n, FirstHalt step c n :=
  Proofs.Computability.CounterMachine.haltTime_dom_iff c

/-- A deterministic run halts in at most one configuration. -/
theorem haltsWith_unique {c left right : σ}
    (hleft : HaltsWith step c left) (hright : HaltsWith step c right) : left = right :=
  Proofs.Computability.CounterMachine.haltsWith_unique hleft hright

theorem runFor_eq_running_iff (fuel : Nat) (c next : σ) :
    runFor step fuel c = .running next ↔ iterate step fuel c = some next :=
  Proofs.Computability.CounterMachine.runFor_eq_running_iff fuel c next

theorem runFor_eq_halted_iff (fuel remaining : Nat) (c last : σ) :
    runFor step fuel c = .halted remaining last ↔
      ∃ n, n + remaining + 1 = fuel ∧ iterate step n c = some last ∧ step last = none :=
  Proofs.Computability.CounterMachine.runFor_eq_halted_iff fuel remaining c last

theorem haltWithin_eq_some_iff (fuel n : Nat) (c : σ) :
    haltWithin step fuel c = some n ↔ FirstHalt step c n ∧ n ≤ fuel :=
  Proofs.Computability.CounterMachine.haltWithin_eq_some_iff fuel n c

theorem haltWithin_eq_none_iff (fuel : Nat) (c : σ) :
    haltWithin step fuel c = none ↔ iterate step fuel c ≠ none :=
  Proofs.Computability.CounterMachine.haltWithin_eq_none_iff fuel c

/-! ### Simulation transfer

A map on configurations that commutes with two step functions carries every run notion
across. The two-counter bridge in `Silmaril.Computability.CounterMachine.Two` is an
instance of exactly these theorems. -/

variable {source : σ → Option σ} {target : τ → Option τ} {embed : σ → τ}

theorem step_none_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) :
    target (embed c) = none ↔ source c = none :=
  Proofs.Computability.CounterMachine.step_none_map h c

theorem iterate_map (h : ∀ c, target (embed c) = (source c).map embed) (n : Nat) (c : σ) :
    iterate target n (embed c) = (iterate source n c).map embed :=
  Proofs.Computability.CounterMachine.iterate_map h n c

theorem runFor_map (h : ∀ c, target (embed c) = (source c).map embed) (fuel : Nat) (c : σ) :
    runFor target fuel (embed c) = (runFor source fuel c).map embed :=
  Proofs.Computability.CounterMachine.runFor_map h fuel c

theorem firstHalt_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) (n : Nat) :
    FirstHalt target (embed c) n ↔ FirstHalt source c n :=
  Proofs.Computability.CounterMachine.firstHalt_map h c n

theorem haltWithin_map (h : ∀ c, target (embed c) = (source c).map embed) (fuel : Nat) (c : σ) :
    haltWithin target fuel (embed c) = haltWithin source fuel c :=
  Proofs.Computability.CounterMachine.haltWithin_map h fuel c

theorem haltTime_map (h : ∀ c, target (embed c) = (source c).map embed) (c : σ) :
    haltTime target (embed c) = haltTime source c :=
  Proofs.Computability.CounterMachine.haltTime_map h c

theorem haltsWith_map (h : ∀ c, target (embed c) = (source c).map embed)
    (hembed : Function.Injective embed) (c last : σ) :
    HaltsWith target (embed c) (embed last) ↔ HaltsWith source c last :=
  Proofs.Computability.CounterMachine.haltsWith_map h hembed c last

end Dynamics

/-! ## Instructions and steps -/

namespace Machine

variable {Q : Type} {k : Nat} (m : Machine Q k)

theorem step_inc {c : Config Q k} {r : Fin k} {target : Q}
    (h : m.transition c.state = .inc r target) :
    m.step c = some ⟨target, Function.update c.counters r (c.counters r + 1)⟩ := by
  simp [Machine.step, h]

theorem step_decOrJump_zero {c : Config Q k} {r : Fin k} {positive zero : Q}
    (h : m.transition c.state = .decOrJump r positive zero) (hzero : c.counters r = 0) :
    m.step c = some ⟨zero, c.counters⟩ := by
  simp [Machine.step, h, hzero]

theorem step_decOrJump_succ {c : Config Q k} {r : Fin k} {positive zero : Q} {v : Nat}
    (h : m.transition c.state = .decOrJump r positive zero) (hpos : c.counters r = v + 1) :
    m.step c = some ⟨positive, Function.update c.counters r v⟩ := by
  simp [Machine.step, h, hpos]

theorem step_halt {c : Config Q k} (h : m.transition c.state = .halt) : m.step c = none := by
  simp [Machine.step, h]

/-- A step leaves the counters alone, or changes the counter its instruction names by
one. In particular no instruction touches two counters. -/
theorem step_counters {c next : Config Q k} (h : m.step c = some next) :
    next.counters = c.counters
      ∨ ∃ r, (m.transition c.state).counter = some r
        ∧ (next.counters = Function.update c.counters r (c.counters r + 1)
          ∨ ∃ v, c.counters r = v + 1 ∧ next.counters = Function.update c.counters r v) :=
  Proofs.Computability.CounterMachine.step_counters h

/-- A counter the current instruction does not name survives the step. -/
theorem step_counters_of_ne {c next : Config Q k} {r : Fin k} (h : m.step c = some next)
    (hne : (m.transition c.state).counter ≠ some r) : next.counters r = c.counters r :=
  Proofs.Computability.CounterMachine.step_counters_of_ne h hne

theorem step_counters_le {c next : Config Q k} (h : m.step c = some next) (r : Fin k) :
    next.counters r ≤ c.counters r + 1 :=
  Proofs.Computability.CounterMachine.step_counters_le h r

/-! ## Runs -/

@[simp] theorem runFrom_zero (c : Config Q k) : m.runFrom 0 c = some c := rfl

theorem runFrom_succ (n : Nat) (c : Config Q k) :
    m.runFrom (n + 1) c = (m.step c).bind (m.runFrom n) := rfl

theorem runFrom_add (i j : Nat) (c : Config Q k) :
    m.runFrom (i + j) c = (m.runFrom i c).bind (m.runFrom j) :=
  Dynamics.iterate_add i j c

theorem runFrom_succ_last (n : Nat) (c : Config Q k) :
    m.runFrom (n + 1) c = (m.runFrom n c).bind m.step :=
  Dynamics.iterate_succ_last n c

theorem runFrom_none_of_le {i j : Nat} {c : Config Q k}
    (hle : i ≤ j) (h : m.runFrom i c = none) : m.runFrom j c = none :=
  Dynamics.iterate_none_of_le hle h

/-- A time bound is a space bound: `n` instructions add at most `n` to any counter. -/
theorem runFrom_counters_le {c last : Config Q k} {n : Nat}
    (h : m.runFrom n c = some last) (r : Fin k) : last.counters r ≤ c.counters r + n :=
  Proofs.Computability.CounterMachine.runFrom_counters_le h r

/-- With bounded input and bounded time, every counter stays bounded. -/
theorem run_counters_le {input : Fin k → Nat} {last : Config Q k} {n : Nat}
    (h : m.run input n = some last) (r : Fin k) : last.counters r ≤ input r + n :=
  Proofs.Computability.CounterMachine.runFrom_counters_le h r

/-! ## Halting -/

theorem firstHaltFrom_succ_iff (c : Config Q k) (n : Nat) :
    m.FirstHaltFrom c (n + 1) ↔ ∃ last, m.runFrom n c = some last ∧ m.step last = none :=
  Iff.rfl

theorem firstHalt_succ_iff (input : Fin k → Nat) (n : Nat) :
    m.FirstHalt input (n + 1) ↔ ∃ last, m.run input n = some last ∧ m.step last = none :=
  Iff.rfl

theorem not_firstHalt_zero (input : Fin k → Nat) : ¬ m.FirstHalt input 0 := id

theorem firstHaltFrom_iff_first_none (c : Config Q k) (n : Nat) :
    m.FirstHaltFrom c n ↔ m.runFrom n c = none ∧ ∀ i < n, m.runFrom i c ≠ none :=
  Dynamics.firstHalt_iff_first_none c n

@[simp] theorem mem_haltTimeFrom_iff (c : Config Q k) (n : Nat) :
    n ∈ m.haltTimeFrom c ↔ m.FirstHaltFrom c n :=
  Dynamics.mem_haltTime_iff c n

@[simp] theorem mem_haltTime_iff (input : Fin k → Nat) (n : Nat) :
    n ∈ m.haltTime input ↔ m.FirstHalt input n :=
  Dynamics.mem_haltTime_iff (m.initial input) n

theorem firstHaltFrom_unique {c : Config Q k} {i j : Nat}
    (hi : m.FirstHaltFrom c i) (hj : m.FirstHaltFrom c j) : i = j :=
  Dynamics.firstHalt_unique hi hj

/-- The first-halt time on an input is unique: the model is deterministic. -/
theorem firstHalt_unique {input : Fin k → Nat} {i j : Nat}
    (hi : m.FirstHalt input i) (hj : m.FirstHalt input j) : i = j :=
  Dynamics.firstHalt_unique hi hj

theorem haltTimeFrom_dom_iff (c : Config Q k) :
    (m.haltTimeFrom c).Dom ↔ ∃ n, m.FirstHaltFrom c n :=
  Dynamics.haltTime_dom_iff c

/-- The halting configuration of a run is unique. -/
theorem haltsWithFrom_unique {c left right : Config Q k}
    (hleft : m.HaltsWithFrom c left) (hright : m.HaltsWithFrom c right) : left = right :=
  Dynamics.haltsWith_unique hleft hright

theorem haltWithinFrom_eq_some_iff (fuel n : Nat) (c : Config Q k) :
    m.haltWithinFrom fuel c = some n ↔ m.FirstHaltFrom c n ∧ n ≤ fuel :=
  Dynamics.haltWithin_eq_some_iff fuel n c

theorem haltWithin_eq_some_iff (input : Fin k → Nat) (fuel n : Nat) :
    m.haltWithin input fuel = some n ↔ m.FirstHalt input n ∧ n ≤ fuel :=
  Dynamics.haltWithin_eq_some_iff fuel n (m.initial input)

theorem haltWithinFrom_eq_none_iff (fuel : Nat) (c : Config Q k) :
    m.haltWithinFrom fuel c = none ↔ m.runFrom fuel c ≠ none :=
  Dynamics.haltWithin_eq_none_iff fuel c

/-! ## The computed function -/

theorem computes_of_evalWithin {fuel : Nat} {i : Fin k} {input : Fin k → Nat} {value : Nat}
    (h : m.evalWithin fuel i input = some value) : m.Computes i input value :=
  Proofs.Computability.CounterMachine.computes_of_evalWithin h

/-- The relational specification is exactly what the executable evaluator finds, given
enough fuel. -/
theorem computes_iff_evalWithin {i : Fin k} {input : Fin k → Nat} {value : Nat} :
    m.Computes i input value ↔ ∃ fuel, m.evalWithin fuel i input = some value :=
  Proofs.Computability.CounterMachine.computes_iff_evalWithin

/-- `Machine.Computes` is single-valued, so a counter machine computes a partial
function. -/
theorem computes_unique {i : Fin k} {input : Fin k → Nat} {left right : Nat}
    (hleft : m.Computes i input left) (hright : m.Computes i input right) : left = right :=
  Proofs.Computability.CounterMachine.computes_unique hleft hright

end Machine
end Silmaril.Computability.CounterMachine
