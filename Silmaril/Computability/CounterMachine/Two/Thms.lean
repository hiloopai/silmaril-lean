module

public import Silmaril.Computability.CounterMachine.Two.Defs
public import Silmaril.Computability.CounterMachine.Thms
import Silmaril.Proofs.Computability.CounterMachine.Two

/-!
# The two-counter specialization is the `k = 2` model

`Machine.toGeneral` and `Config.toGeneral` carry a two-counter machine into the general
model, `ofGeneral` carries it back, and the two are mutually inverse. The step functions
agree under the embedding (`step_toGeneral`), so by the simulation transfer theorems of
`CounterMachine.Thms` every run notion agrees: the step-indexed runs, the bounded run
results, first-halt times, the partial halt time and the halting configuration.

## What is not proved here

Minsky's universality theorem — that two counters suffice to simulate `k` counters, by
Gödel-encoding the contents `c₀, …, c_{k-1}` as `2^c₀ · 3^c₁ ⋯` in one counter and using
the other as scratch for the multiply and divide loops, and hence that two-counter
machines are Turing-complete — is *not* proved in this library. Neither is any reduction
between this model and Mathlib's `Turing.TM0`–`TM2` or CSLib's `Cslib.URM`. What is
proved is this bridge: the ergonomic two-counter presentation and the `k = 2` case of
the general model are behaviourally the same machine.
-/

public section

namespace Silmaril.Computability.CounterMachine.Two

open Silmaril.Proofs.Computability.CounterMachine.Two (counters_eq)

variable {Q : Type}

/-! ## Counter contents on `Fin 2` -/

@[simp] theorem counters_zero (a b : Nat) : counters a b 0 = a := rfl

@[simp] theorem counters_one (a b : Nat) : counters a b 1 = b := rfl

theorem counters_apply_eq (contents : Fin 2 → Nat) :
    counters (contents 0) (contents 1) = contents :=
  counters_eq contents

/-! ## The embedding is a bijection -/

theorem Instruction.ofGeneral_toGeneral (i : Instruction Q) :
    Instruction.ofGeneral i.toGeneral = i :=
  Proofs.Computability.CounterMachine.Two.ofGeneral_toGeneral_instruction i

theorem Instruction.toGeneral_ofGeneral (i : CounterMachine.Instruction Q 2) :
    (Instruction.ofGeneral i).toGeneral = i :=
  Proofs.Computability.CounterMachine.Two.toGeneral_ofGeneral_instruction i

theorem Machine.ofGeneral_toGeneral (m : Machine Q) : Machine.ofGeneral m.toGeneral = m :=
  Proofs.Computability.CounterMachine.Two.ofGeneral_toGeneral m

theorem Machine.toGeneral_ofGeneral (m : CounterMachine.Machine Q 2) :
    (Machine.ofGeneral m).toGeneral = m :=
  Proofs.Computability.CounterMachine.Two.toGeneral_ofGeneral m

theorem Config.ofGeneral_toGeneral (c : Config Q) : Config.ofGeneral c.toGeneral = c :=
  Proofs.Computability.CounterMachine.Two.ofGeneral_toGeneral_config c

theorem Config.toGeneral_ofGeneral (c : CounterMachine.Config Q 2) :
    (Config.ofGeneral c).toGeneral = c :=
  Proofs.Computability.CounterMachine.Two.toGeneral_ofGeneral_config c

theorem Config.toGeneral_injective : Function.Injective (Config.toGeneral (Q := Q)) :=
  Proofs.Computability.CounterMachine.Two.toGeneral_config_injective

/-! ## The behaviour-preserving bridge -/

/-- One instruction of a two-counter machine is one instruction of its image in the
`k = 2` model. -/
theorem Machine.step_toGeneral (m : Machine Q) (c : Config Q) :
    m.toGeneral.step c.toGeneral = (m.step c).map Config.toGeneral :=
  Proofs.Computability.CounterMachine.Two.step_toGeneral m c

/-- The same reading of a `k = 2` machine's own step. -/
theorem Machine.step_ofGeneral (m : CounterMachine.Machine Q 2) (c : CounterMachine.Config Q 2) :
    m.step c = ((Machine.ofGeneral m).step (Config.ofGeneral c)).map Config.toGeneral :=
  Proofs.Computability.CounterMachine.Two.step_ofGeneral m c

theorem Machine.runFor_toGeneral (m : Machine Q) (fuel : Nat) (c : Config Q) :
    m.toGeneral.runFor fuel c.toGeneral = (m.runFor fuel c).map Config.toGeneral :=
  Proofs.Computability.CounterMachine.Two.runFor_toGeneral m fuel c

theorem Machine.runFrom_toGeneral (m : Machine Q) (n : Nat) (c : Config Q) :
    m.toGeneral.runFrom n c.toGeneral = (m.runFrom n c).map Config.toGeneral :=
  Proofs.Computability.CounterMachine.Two.runFrom_toGeneral m n c

theorem Machine.firstHaltFrom_toGeneral (m : Machine Q) (c : Config Q) (n : Nat) :
    m.toGeneral.FirstHaltFrom c.toGeneral n ↔ m.FirstHaltFrom c n :=
  Proofs.Computability.CounterMachine.Two.firstHaltFrom_toGeneral m c n

theorem Machine.haltWithinFrom_toGeneral (m : Machine Q) (fuel : Nat) (c : Config Q) :
    m.toGeneral.haltWithinFrom fuel c.toGeneral = m.haltWithinFrom fuel c :=
  Proofs.Computability.CounterMachine.Two.haltWithinFrom_toGeneral m fuel c

theorem Machine.haltTimeFrom_toGeneral (m : Machine Q) (c : Config Q) :
    m.toGeneral.haltTimeFrom c.toGeneral = m.haltTimeFrom c :=
  Proofs.Computability.CounterMachine.Two.haltTimeFrom_toGeneral m c

theorem Machine.haltsWithFrom_toGeneral (m : Machine Q) (c last : Config Q) :
    m.toGeneral.HaltsWithFrom c.toGeneral last.toGeneral ↔ m.HaltsWithFrom c last :=
  Proofs.Computability.CounterMachine.Two.haltsWithFrom_toGeneral m c last

@[simp] theorem Machine.initial_toGeneral (m : Machine Q) (a b : Nat) :
    m.toGeneral.initial (counters a b) = (m.initial a b).toGeneral := rfl

theorem Machine.firstHalt_toGeneral (m : Machine Q) (a b n : Nat) :
    m.toGeneral.FirstHalt (counters a b) n ↔ m.FirstHalt a b n :=
  Proofs.Computability.CounterMachine.Two.firstHalt_toGeneral m a b n

theorem Machine.haltWithin_toGeneral (m : Machine Q) (a b fuel : Nat) :
    m.toGeneral.haltWithin (counters a b) fuel = m.haltWithin a b fuel :=
  Proofs.Computability.CounterMachine.Two.haltWithin_toGeneral m a b fuel

theorem Machine.haltTime_toGeneral (m : Machine Q) (a b : Nat) :
    m.toGeneral.haltTime (counters a b) = m.haltTime a b :=
  Proofs.Computability.CounterMachine.Two.haltTime_toGeneral m a b

/-- The reverse reading: the behaviour of a `k = 2` machine is the behaviour of a
two-counter machine, so specializing loses nothing. -/
theorem Machine.firstHaltFrom_ofGeneral (m : CounterMachine.Machine Q 2)
    (c : CounterMachine.Config Q 2) (n : Nat) :
    m.FirstHaltFrom c n ↔ (Machine.ofGeneral m).FirstHaltFrom (Config.ofGeneral c) n :=
  Proofs.Computability.CounterMachine.Two.firstHaltFrom_ofGeneral m c n

theorem Machine.haltTimeFrom_ofGeneral (m : CounterMachine.Machine Q 2)
    (c : CounterMachine.Config Q 2) :
    m.haltTimeFrom c = (Machine.ofGeneral m).haltTimeFrom (Config.ofGeneral c) :=
  Proofs.Computability.CounterMachine.Two.haltTimeFrom_ofGeneral m c

/-! ## The run algebra of the specialization

These restate the shared theorems of `CounterMachine.Thms` for a two-counter machine. -/

@[simp] theorem Machine.runFrom_zero (m : Machine Q) (c : Config Q) : m.runFrom 0 c = some c :=
  rfl

theorem Machine.runFrom_succ (m : Machine Q) (n : Nat) (c : Config Q) :
    m.runFrom (n + 1) c = (m.step c).bind (m.runFrom n) := rfl

theorem Machine.runFrom_succ_last (m : Machine Q) (n : Nat) (c : Config Q) :
    m.runFrom (n + 1) c = (m.runFrom n c).bind m.step :=
  Dynamics.iterate_succ_last n c

theorem Machine.runFrom_add (m : Machine Q) (i j : Nat) (c : Config Q) :
    m.runFrom (i + j) c = (m.runFrom i c).bind (m.runFrom j) :=
  Dynamics.iterate_add i j c

theorem Machine.run_succ_last (m : Machine Q) (a b n : Nat) :
    m.run a b (n + 1) = (m.run a b n).bind m.step :=
  Dynamics.iterate_succ_last n (m.initial a b)

theorem Machine.firstHaltFrom_succ_iff (m : Machine Q) (c : Config Q) (n : Nat) :
    m.FirstHaltFrom c (n + 1) ↔ ∃ last, m.runFrom n c = some last ∧ m.step last = none :=
  Iff.rfl

theorem Machine.firstHalt_succ_iff (m : Machine Q) (a b n : Nat) :
    m.FirstHalt a b (n + 1) ↔ ∃ last, m.run a b n = some last ∧ m.step last = none :=
  Iff.rfl

theorem Machine.not_firstHalt_zero (m : Machine Q) (a b : Nat) : ¬ m.FirstHalt a b 0 := id

theorem Machine.firstHaltFrom_iff_first_none (m : Machine Q) (c : Config Q) (n : Nat) :
    m.FirstHaltFrom c n ↔ m.runFrom n c = none ∧ ∀ i < n, m.runFrom i c ≠ none :=
  Dynamics.firstHalt_iff_first_none c n

@[simp] theorem Machine.mem_haltTimeFrom_iff (m : Machine Q) (c : Config Q) (n : Nat) :
    n ∈ m.haltTimeFrom c ↔ m.FirstHaltFrom c n :=
  Dynamics.mem_haltTime_iff c n

@[simp] theorem Machine.mem_haltTime_iff (m : Machine Q) (a b n : Nat) :
    n ∈ m.haltTime a b ↔ m.FirstHalt a b n :=
  Dynamics.mem_haltTime_iff (m.initial a b) n

theorem Machine.firstHalt_unique (m : Machine Q) {a b : Nat} {i j : Nat}
    (hi : m.FirstHalt a b i) (hj : m.FirstHalt a b j) : i = j :=
  Dynamics.firstHalt_unique hi hj

theorem Machine.haltsWithFrom_unique (m : Machine Q) {c left right : Config Q}
    (hleft : m.HaltsWithFrom c left) (hright : m.HaltsWithFrom c right) : left = right :=
  Dynamics.haltsWith_unique hleft hright

theorem Machine.haltWithinFrom_eq_some_iff (m : Machine Q) (fuel n : Nat) (c : Config Q) :
    m.haltWithinFrom fuel c = some n ↔ m.FirstHaltFrom c n ∧ n ≤ fuel :=
  Dynamics.haltWithin_eq_some_iff fuel n c

theorem Machine.haltWithin_eq_some_iff (m : Machine Q) (a b fuel n : Nat) :
    m.haltWithin a b fuel = some n ↔ m.FirstHalt a b n ∧ n ≤ fuel :=
  Dynamics.haltWithin_eq_some_iff fuel n (m.initial a b)

end Silmaril.Computability.CounterMachine.Two
