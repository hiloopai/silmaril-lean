# Measured problem-to-beaver families

A family supplies a predicate on problem instances, a natural-valued size
measure, and a program for each instance. A separate cost model supplies the
partial, single-valued relation giving the number of transitions until the
first halt. Recognition is halting if and only if the instance is true.
An initial halt costs zero. [Definitions](../../../Silmaril/Computability/MeasuredFamily/Defs.lean)

`GlobalBigO` uses one positive natural multiplier for all true instances.
`EventuallyBigO` uses one multiplier on all sufficiently large size fibers
via Mathlib's `Filter.atTop` on `Nat`. Passing from eventual to global
requires a uniform finite budget on the true instances below each cutoff.
Where the comparison function vanishes, a global bound also requires an
immediate halt. The equivalence is exact, including for infinite fibers.
The examples keep every positive size represented while making the size-zero
fiber contain arbitrarily long runs. [Theorems](../../../Silmaril/Computability/MeasuredFamily/Thms.lean) · [Examples](../../../Silmaril/Computability/MeasuredFamily/Examples.lean)

A polynomial clock has an explicit coefficient and degree, with budget
`coefficient * (size + 1)^degree`. The same constants give an exponential
budget `2 ^ (coefficient * (size + 1)^degree)`. Given a recognizer and a
simulator that reports whether a first halt falls at or before the deadline,
either clocked test is correct on every input exactly when the budget covers
all true instances. Polynomial bounds transport along polynomial size
changes with polynomial overhead in the original first-halt cost on true
instances.
[Theorems](../../../Silmaril/Computability/MeasuredFamily/Thms.lean)

The deterministic adapter counts transitions using the shared
`Silmaril.Semantics.Operational.StepsN` relation. Its executable search checks
the initial state and includes the state reached on the last unit of fuel.
A TM2 instantiation can use Mathlib's `Turing.initList` and
`Turing.FinTM2.step` with this adapter. To connect to
`StateTransition.EvalsTo`, relate a sized path to evaluation at `some final`
and require `step final = none` at that endpoint. This counts transitions
into the terminal configuration. [Adapter](../../../Silmaril/Computability/MeasuredFamily/StepMachine/Thms.lean) · [Mathlib TM2](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/Computable.lean)

For checked fuel initialization and bounded simulation of fixed finite TM2
programs on canonical binary and unary Nat inputs, see
[Uniform halting clocks](uniform-halting-clocks.md).

The checked cost bounds concern the abstract model's primitive transitions.
Standard `P` and `EXPTIME` upper bounds for an encoded language require
a fixed input encoding with efficient validation or decoding, a uniform
compiler with polynomial time and output length, and an efficiently computed
size that is polynomially bounded in the encoding length. A fixed machine
must compute and enforce the clock effectively. Polynomial simulation
overhead in the encoding length, program length, and numeric budget suffices
for these respective upper bounds with the polynomial and exponential clocks.

## Space follow-up

- **Peak space.** Add a model-specific `spaceUsed : State → Nat` and a
  `FirstHaltWithinSpace program cap` predicate on sized paths. Include the
  initial and terminal configurations in the cap check. An exact peak is the
  maximum along that path. The model should specify which workspace is
  charged, which input and program data are read-only, and any additional
  state needed to account for visited or allocated cells.
- **Capped simulator.** For a fixed program and input, supply a bound `N`
  on the number of complete configurations that fit the cap. Include the
  control state, input and work head positions, and mutable contents in the
  configuration. Prove that the first halt within the cap visits distinct
  configurations by determinism. The simulator can check space before
  accepting a halt, reject on overflow, and reject when an inclusive clock
  of `N` transitions expires. It can keep the current configuration and a
  binary counter with `O(log (N + 1))` bits. A checked repeated configuration
  also certifies that the run will loop. The simulator contract should
  state `runWithinSpace program cap = true ↔ FirstHaltWithinSpace program cap`.
- **PSPACE obligations.** Specify and verify a total capped simulator whose
  peak workspace is polynomial in the encoded input length on every input,
  including false instances. This includes preprocessing, the cap and
  counter, and the implementation of each step, including detecting overflow
  without excess allocation. Prove the configuration bound is effectively
  available with polynomial bit length. The recognizer and a capped first
  halt on every true input then establish the Boolean answer's correctness.
- **Space beaver.** Given a finite set of programs of code size at most
  `n` in a fixed model and initial-input convention, take the maximum
  exact peak space among first-halting runs. An `Option Nat` distinguishes
  the empty set of halting programs from a maximum of zero. Prove membership
  bounds and attainment when the maximum exists. A separate capped variant
  can use an effective finite program enumeration and the capped simulator.
