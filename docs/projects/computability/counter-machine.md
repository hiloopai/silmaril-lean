# Counter machines (Minsky machines)

A deterministic `k`-counter machine is a finite control over `k` counters holding
natural numbers. Each control state carries one instruction: add one to a counter,
branch on a counter (subtract one and continue when it is positive, jump elsewhere when
it is zero), or halt. This is Minsky's program machine restricted to
the two counter operations (Marvin L. Minsky, *Computation: Finite and Infinite
Machines*, Prentice-Hall, 1967, Chapter 11).

[`CounterMachine.Defs`](../../../Silmaril/Computability/CounterMachine/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/CounterMachine/Thms.lean) ·
[`Two.Defs`](../../../Silmaril/Computability/CounterMachine/Two/Defs.lean) ·
[`Two.Thms`](../../../Silmaril/Computability/CounterMachine/Two/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/CounterMachine/Examples.lean)

## Why a new model

Neither Mathlib nor CSLib carries this machine. CSLib's
[`Cslib.URM`](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/cslib/Cslib/Computability/URM/Defs.lean)
is the Shepherdson–Sturgis unlimited register machine: unboundedly many registers, a
program counter over an instruction list, and the primitives zero, successor, transfer
and jump-on-equal. A counter machine instead has a fixed counter count, a finite control
rather than a program counter, and takes decrement-or-branch as a primitive — no
instruction copies or zeroes a register in one step. Mathlib's `Turing.TM0`–`TM2` are
tape machines. The counter model is therefore defined here, in the step-count convention
of [`BusyBeaver`](busy-beaver.md): a run that executes `n` instructions and then meets a
halt first halts at step `n + 1`, the halt included.

## The model

`Instruction Q k` is `inc r target`, `decOrJump r positive zero` or `halt`, over control
states `Q` and counters indexed by `Fin k`. A `Machine Q k` is a start state and one
instruction per state; a `Config Q k` is a control state together with the counter
contents `Fin k → Nat`, so a counter write is `Function.update`. Finiteness of the
control is the choice of `Q`; `Program k` packages the standard `Fin (maxState + 1)`
presentation, which makes a machine finite data, and `Program.rows` materializes its
table in state order.

`Machine.step` is a partial function on configurations, where `none` is the halt, and the
run algebra is stated once for a bare step function `σ → Option σ` in the `Dynamics`
namespace: `runFor` (bounded, returning unused fuel), `iterate` (the configuration after
`n` steps), `FirstHalt`, `HaltsWith`, the executable `haltWithin` and the partial
`haltTime` as an unbounded minimization. The machine-level `runFrom`, `FirstHaltFrom`,
`haltWithinFrom`, `haltTimeFrom` and their input-level forms (`run`, `FirstHalt`,
`haltWithin`, `haltTime`) are these at `m.step`.

Proved in [`Thms`](../../../Silmaril/Computability/CounterMachine/Thms.lean):

- The run algebra: `iterate_add`, `iterate_succ_last`, `iterate_none_of_le`,
  `iterate_eq_none_of_lt` (past its first halt a run stays undefined),
  `firstHalt_iff_first_none`, `mem_haltTime_iff`, `haltTime_dom_iff`, and the bounded
  realizations `runFor_eq_running_iff`, `runFor_eq_halted_iff`,
  `haltWithin_eq_some_iff`, `haltWithin_eq_none_iff`.
- Determinism: `firstHalt_unique` (the first-halt time is unique) and
  `haltsWith_unique` (a run halts in at most one configuration), from which
  `Machine.computes_unique` gives that `Machine.Computes i input output` — halt on
  `input` with `output` in counter `i` — is single-valued, so a counter machine computes
  a partial function.
- The executable evaluator against that specification:
  `Machine.computes_iff_evalWithin` says `Computes` holds exactly when the bounded
  `evalWithin` finds the value at some fuel.
- Counter movement: `Machine.step_counters` (a step leaves the counters alone or changes
  the one counter its instruction names by one — no instruction touches two counters),
  `step_counters_of_ne`, `step_counters_le`, and the space bound
  `Machine.run_counters_le`: after `n` instructions no counter exceeds its input plus
  `n`. A time bound is a space bound.
- Simulation transfer: a map on configurations that commutes with two step functions
  (`∀ c, target (embed c) = (source c).map embed`) carries every run notion across —
  `iterate_map`, `runFor_map`, `firstHalt_map`, `haltWithin_map`, `haltTime_map`, and
  `haltsWith_map` for an injective embedding.

## Two counters

[`Two.Defs`](../../../Silmaril/Computability/CounterMachine/Two/Defs.lean) is the `k = 2`
specialization written the way Minsky's two-register machines usually are: instructions
`incA`, `incB`, `decAOrJump`, `decBOrJump`, `halt`, and a configuration whose counters
are the plain fields `a` and `b`. That presentation has decidable equality and is
convenient to compute with and to prove about.

[`Two.Thms`](../../../Silmaril/Computability/CounterMachine/Two/Thms.lean) proves it is the
`k = 2` case of the general model and nothing else:

- `Machine.toGeneral` / `Config.toGeneral` embed it (counter `0` is `a`, counter `1` is
  `b`), `ofGeneral` maps back, and the two are mutually inverse on instructions,
  machines and configurations (`Machine.ofGeneral_toGeneral`,
  `Machine.toGeneral_ofGeneral`, `Config.ofGeneral_toGeneral`,
  `Config.toGeneral_ofGeneral`, `Config.toGeneral_injective`). The embedding is onto:
  every `CounterMachine.Machine Q 2` is the image of a two-counter machine.
- `Machine.step_toGeneral` is the bridge: one instruction of the two-counter machine is
  one instruction of its image.
- Every run notion follows from it by the transfer theorems above —
  `Machine.runFor_toGeneral`, `runFrom_toGeneral`, `firstHaltFrom_toGeneral`,
  `haltWithinFrom_toGeneral`, `haltTimeFrom_toGeneral`, `haltsWithFrom_toGeneral`, and
  the input-level `firstHalt_toGeneral`, `haltWithin_toGeneral`, `haltTime_toGeneral`.
- The reverse reading, `Machine.firstHaltFrom_ofGeneral` and
  `Machine.haltTimeFrom_ofGeneral`: the behaviour of a `k = 2` machine is the behaviour
  of a two-counter machine, so specializing loses nothing.

## Examples

[`Examples`](../../../Silmaril/Computability/CounterMachine/Examples.lean) carries four
machines with their behaviour proved or checked:

- `clear` zeroes a counter: `clear_firstHalt` gives the exact first-halt time `a + 2` on
  input `a` — `a` decrements, one zero branch and the halt.
- `add` drains `b` into `a`: `add_run` is the exact configuration after `2 * b`
  instructions, `add_haltsWith` the halting configuration, and `add_firstHalt` the exact
  time `2 * b + 2`. Through the bridge, `add_general_firstHalt`,
  `add_general_haltTime` and `add_general_computes` restate the same behaviour in the
  general model: `add.toGeneral.Computes 0 (Two.counters a b) (a + b)`. This is what the
  bridge is for — prove in the presentation that is easy to compute with, then transport.
- `loop` never halts: `loop_not_firstHalt` for every input and step count, and
  `loop_haltTime_not_dom` for the empty halt-time domain.
- `sum3` is a three-counter machine draining counters `1` and `2` into counter `0`. Its
  exact first-halt time (17 on the contents `2, 3, 4`) and the counter contents at the
  halt are checked by `#guard`, and the executable run discharges the relational
  specification through `computes_of_evalWithin`.

## What is not proved

Minsky's universality theorem — that two counters suffice to simulate `k` counters, by
Gödel-encoding the contents `c₀, …, c_{k-1}` as `2^c₀ · 3^c₁ ⋯` in one counter and using
the other as scratch for the multiply and divide loops, and hence that two-counter
machines are Turing-complete — is **not** proved here. The frontier is exactly that: the
library has the `k`-counter model, its run algebra, its determinism, its space bound, and
the proved equivalence of the two-counter presentation with the `k = 2` model. It has no
reduction between counter machines and Mathlib's `Turing.TM0`–`TM2`, no reduction to or
from CSLib's `Cslib.URM`, and no counter-machine halting-problem statement. Nothing in
the development asserts a simulation it does not prove: the two-counter bridge is an
embedding of a presentation, not a reduction of counter count.

The `#guard` facts about `sum3` and the other machines are checked computations on fixed
inputs, not general correctness theorems; the general statements proved for `clear`,
`add` and `loop` are the ones quantified over all inputs.
