# Nondeterministic time bounds for binary finite-model spectra

Fix a finite relational signature and a closed first-order sentence with equality. On a
canonical, most-significant-bit-first size word for a positive integer `n`, the program
computes the table length `t = Σᵣ n^arity(r)`. It makes exactly `t` binary choices, writing
one bit per choice, and evaluates the resulting table. Empty inputs and words beginning with
zero halt in rejection before any choices. An empty signature yields a zero-length table
and the program proceeds straight to verification. A nullary relation contributes one bit.
[Word program](../../../Silmaril/Computability/FiniteSpectrum/Nondeterministic/Defs.lean)

## Word program

The machine uses finite control, unsigned word registers, a read-only input bank, and a
writable bit bank. The signature and formula specialize the control and register allocation.
Registers support load, addition, subtraction, multiplication, comparison, and Boolean
operations. The bank interface supports bit reads with end markers and single-bit writes.
Branches, jumps, and binary choices have unit cost. The width is
`2 + symbols + (maxArity + 1) * m` for an input of `m` bits. The input and bank cursors
are word addresses.

The size scan and layout use the verifier's counted Horner scan and per-symbol multiplication
and addition routines. One dispatch instruction passes control to rejection or the write loop.
On a positive remaining count, the loop tests and decrements the count, chooses either bit,
and writes it at the resulting address. The write's fixed successor is the test. These four
operations are charged on every such transition. At zero the loop tests the count and transfers
control to verification. The verifier starts with both bank cursors at zero. It rereads the size,
checks the end marker at the expected table length, and executes the counted formula traversal.
The certificate bank is read-only during this call. The verifier's local instruction mapping is described in
its contract. [Counted verifier](finite-spectrum-verifier.md#word-cost-convention)

Lean represents a filled suffix by a list, with the next write prepending one cell. When
the remaining count reaches zero the list already has the verifier's table order. The
representation requires neither a reversal nor a copy of the bank at handoff. For every
write-path prefix, `guessPath_iff` gives the exact decrease in the count and the exact
number of cells added. `guessPath_can_finish` extends every prefix by precisely its remaining
count. The deterministic routines are total, so every branch finishes. `accepts_iff` proves
acceptance equivalence with the canonical binary spectrum. `branch_word_bound` covers the
input, the largest write cursor, and the counted deterministic word values. `branch_time_bound`
charges preparation, all writes, and verification on every branch by
`C * 2^((maxArity + quantifierDepth + 1) * m)` with `C` fixed by the signature and sentence.
[Word-program theorems](../../../Silmaril/Computability/FiniteSpectrum/Nondeterministic/Thms.lean)

## Checked CSLib write loop

The CSLib machine has one running state, the Boolean alphabet with blank, and one work tape.
It takes a prepared unary clock of length `t`, encoded as `t` nonblank input cells. Each clock
cell gives two transitions, each of which writes one bit, moves the work head left and advances
the clock head. One transition on blank halts. The tape theorems give a `RunsInTime` bound of
`t + 1` on all paths and a path of exactly that length for each completed word-program guess.
They identify the work tape's bits in certificate order beginning immediately to the right of
the final work head. [CSLib write-loop theorems](../../../Silmaril/Computability/FiniteSpectrum/Nondeterministic/GuessTape/Thms.lean)

## Bit simulation and remaining proof obligations

In the textbook simulation, a multitape machine measures the input length, rewinds, and
represents each word on a work tape by at most `w` bits. A fixed number of word registers
suffices. Binary comparison, addition and subtraction use scans, and schoolbook multiplication
uses repeated additions and shifts in `O((w + 1)^2)` bit operations. Read-only input and written
bits can use sequential banks with binary cursors. Even returning to a bank's start and scanning
to a requested cell costs at most `O((T + m + 1)(w + 1))` per instruction, since the input has
length `m` and each of `T` instructions writes at most one bit. A tape machine has one binary
branch per choice and uses deterministic work to simulate each other instruction. The resulting
polynomial overhead on every branch preserves `2^{O(m)}` time for `w = O(m)` and singly
exponential `T`. This gives the usual mathematical forward inclusion in `NE` for these
spectra. [Durand, Jones, Makowsky and More, §5.4](https://arxiv.org/abs/0907.5495v1)

The kernel checks the composed word-cost execution and the CSLib write loop given the prepared
clock. A checked end-to-end CSLib result still requires a binary decoder and layout routine on
tapes, a bank handoff to the evaluator, and a simulation connecting the counted arithmetic and
formula traversal to tape instructions. The polynomial-overhead argument above is at the
textbook level. The verifier's deterministic instruction accounting remains at the level of its
instrumented routines.

## Checking

```sh
lake build --wfail +Silmaril.Computability.FiniteSpectrum.Nondeterministic.Thms \
  +Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Thms
make check CHECK_TARGETS='+Silmaril.Computability.FiniteSpectrum.Nondeterministic.Thms +Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Thms'
```
