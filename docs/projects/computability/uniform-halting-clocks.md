# Uniform halting clocks for natural-number inputs

A language is a predicate on `Nat`. The machine receives the canonical input
word on its input stack. Binary uses `Nat.bits` in least-significant-first
order. Unary uses one `true` per successor. Both use the empty word for zero.
At `2^k` the measured lengths are `k + 1` and `2^k`, respectively. All bounds use
the length of the selected encoding and cover every natural-number input.
[Definitions](../../../Silmaril/Computability/UniformHaltingClock/Defs.lean) ·
[Size theorems](../../../Silmaril/Computability/UniformHaltingClock/Thms.lean)

A witness uses one fixed program from the pinned Mathlib TM2 model and supplies
finiteness for every stack alphabet. Time counts TM2 label transitions, including
the transition to the terminal configuration. The Boolean answer is a function
of the terminal finite-control state. The measured family varies the input to
this fixed code. There is no input-dependent program generator. A clock
`C * (size + 1)^d`, or `2^(C * (size + 1)^d)`, covers only accepting inputs
for a recognizer and every input for a decider. The bounded test includes the
configuration reached on the final tick.
[Pinned TM2](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Computability/TuringMachine/Computable.lean) ·
[Measured families](measured-program-families.md)

`hasClockedRecognizer_iff_hasTimeDecider` applies to either budget form, for a
specified encoding. The decider-to-recognizer direction is unconditional for
this model. The checked `acceptOnly` transformation redirects each rejecting
halt to a self-loop and preserves each accepting first halt at exactly the
same transition count.
[Theorem statements](../../../Silmaril/Computability/UniformHaltingClock/Thms.lean)

For the forward direction, `ClockedSimulation` certifies one fixed target
program for a particular source and clock. The first phase on each input
constructs the numeric deadline as a unary tally. The second phase halts with
the exact bounded test result, including on timeout. Their total transition
count is bounded by a polynomial in `size + fuel`. The checked overhead theorem
absorbs that polynomial into a clock of the original kind. The equivalence
uses a `ClockCompiler` supplying these certificates for every source and clock.
A single certificate suffices for `hasTimeDecider_of_clockedSimulation`.
The library proves the TM2 transformation and supplies concrete compilers for
both clock kinds. The statements concern canonical Nat inputs. Corresponding
word-language class results would also need to account for noncanonical words
and the cost comparison with the chosen standard machine model.
[Closure contract](../../../Silmaril/Computability/UniformHaltingClock/Defs.lean) ·
[Forward proof](../../../Silmaril/Proofs/Computability/UniformHaltingClock/Equivalence.lean)

The example recognizes inputs with even encoded length. Its source halts on
members at exactly `size + 1` and loops on odd lengths. The clock constructor
builds the tally in `size + 1` transitions. A second scan consumes it in another
`size + 1` transitions and returns the parity, for both encodings. The scanner
can use the tally itself because its source depends only on input length.
[Checked example](../../../Silmaril/Computability/UniformHaltingClock/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.Thms \
  +Silmaril.Computability.UniformHaltingClock.Examples
```

## Fuel-fed bounded simulation

`FuelSimulation.program` specializes any fixed finite TM2 program into a
simulator with one additional stack over `Unit`. Each tick permits one source
label transition. The simulator reads the fuel, pops one tick and executes the
source statement in the same TM2 transition. A source halt on the last tick
keeps its Boolean answer. An empty tally at a live label halts with timeout in
one transition. An already terminal source needs zero transitions.
[Construction](../../../Silmaril/Computability/UniformHaltingClock/FuelSimulation/Defs.lean)

`Initialized` specifies the handoff. The prepared configuration has the source
label and stack contents, the source control state with the simulator flag set,
and the supplied number of ticks on the extra stack. `run` proves that from
this configuration the simulator halts in at most `fuel + 1` transitions. For
a source halt it agrees with `firstHaltWithin?` on the exact count and gives the
source's Boolean result. For a timeout it proves the source is still live after
`fuel` transitions. For either canonical Nat encoding, `run_input` also proves
that the compiled program's Boolean flag agrees with the measured-family
bounded test, which returns true for either kind of source halt.
[Contracts and theorems](../../../Silmaril/Computability/UniformHaltingClock/FuelSimulation/Thms.lean)

The simulator's transition bound starts at the prepared configuration. The
checked examples cover accepting and rejecting halts on the last tick, a short
deadline, and both live and terminal configurations at zero fuel.
[Checked examples](../../../Silmaril/Computability/UniformHaltingClock/FuelSimulation/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.FuelSimulation.Examples
```

## Input-preserving linear initialization

`linearSetup` moves the input to a scratch stack while adding one unary tick
per symbol and one extra tick at the end of the pass. A second pass moves the
symbols back. `linear_prepares` proves the handoff has exactly `size + 1` ticks,
the original input order and source control, the original contents of every
other source stack, and empty scratch. It takes exactly `2 * (size + 1)` TM2
transitions, including the two boundary transitions on empty input.
[Initializer](../../../Silmaril/Computability/UniformHaltingClock/Initialization/Defs.lean) ·
[Handoff and composition](../../../Silmaril/Computability/UniformHaltingClock/Initialization/Thms.lean)

`Setup.clockedSimulation` composes an initializer satisfying `Setup.Prepares`
with the fuel-fed simulator. Lifting preserves the simulator's step count, so
the phases together take at most `time size + (fuel + 1)` transitions. The
caller supplies `overhead : PolynomialClock` and proves that this sum is at
most `overhead.budget (size + fuel)` for every size, with `fuel` given by the
chosen clock. `compileLinear` uses the overhead `2 * (size + fuel + 1)` to
certify the fixed `size + 1` deadline for arbitrary fixed source code and
either input encoding.
[Checked examples](../../../Silmaril/Computability/UniformHaltingClock/Initialization/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.Initialization.Examples
```

## Polynomial tally compiler

For a fixed positive coefficient `c` and degree `k`, `PolynomialTally.setup`
materializes exactly `c * (size + 1)^k` unary ticks. It saves the raw word on
scratch and borrows the input stack for a unary copy of the base `size + 1`.
Each multiplication copies and restores the base once per current-power token.
The fixed coefficient is a sequence of pushes in a TM2 statement. Preparation
then restores the raw word in order, clears scratch, and transfers control to
the simulator. The other source stacks and source control are preserved.
[Construction](../../../Silmaril/Computability/UniformHaltingClock/PolynomialTally/Defs.lean)

The preparation bound is `(6*k + 12) * (size + fuel + 1)` TM2 transitions.
`PolynomialTally.compiler` uses the verified handoff and the simulator's
`fuel + 1` bound to instantiate `ClockCompiler` for every polynomial clock.
`hasPolynomialClock_iff_hasPolynomialDecider` therefore holds without compiler
hypotheses for either canonical encoding. `polynomial_majorant` also covers
deadlines given by arbitrary `Polynomial Nat` evaluations, including the zero
polynomial and size zero. These theorems use fixed finite TM2 and the repository's
transition count.
[Theorems](../../../Silmaril/Computability/UniformHaltingClock/PolynomialTally/Thms.lean) ·
[Checked examples](../../../Silmaril/Computability/UniformHaltingClock/PolynomialTally/Examples.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.PolynomialTally.Examples
```

## Exponential tally compiler

The exponential compiler first uses the polynomial tally routine to build
`p = c * (size + 1)^k` countdown ticks. The doubling routine saves the raw word,
seeds a unary tally with one token, and doubles it once per countdown tick.
It transfers exactly `2^p` tokens to the fuel stack, restores the raw word in
order, and clears scratch. Sequencing the two routines adds their checked
transition counts. In the concrete TM2 lift, both routines preserve source
control and all other source stacks.
[Construction and compiler](../../../Silmaril/Computability/UniformHaltingClock/ExponentialTally/Thms.lean)

At tally size `a`, one round takes exactly `3*a + 3` TM2 transitions. Summing the
round costs gives `3*(2^p - 1) + 3*p`. The doubling routine's exact total adds
`2*(size + 1)` for the raw-word scans and `2^p + 2` for testing the exhausted
countdown and transferring the tally. Since `p ≤ 2^p`, the total preparation
and simulation cost is bounded by `(6*k + 20) * (size + 2^p + 1)` transitions.
The resulting exponential clock equivalence applies to canonical binary and
unary Nat inputs in fixed finite TM2.
[Geometric-series proof](../../../Silmaril/Proofs/Computability/UniformHaltingClock/ExponentialTally/Doubling.lean)

```sh
lake build --wfail +Silmaril.Computability.UniformHaltingClock.ExponentialTally.Examples
```
