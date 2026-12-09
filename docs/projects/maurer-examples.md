# Maurer machines by example

Start with a single bit. Give it instructions, embed it in a register
bank, then try to recover the bit from a bank computation. The interesting
case is an instruction whose reply depends on a cell outside its input region.

Import [MaurerExamples.Thms](../../Silmaril/Semantics/MaurerExamples/Thms.lean)
for the entire tutorial. To try the Lean blocks, copy them in order into a
file and run `lake env lean` on it after building the examples.

## 1. Flip a bit twice

[Bit](../../Silmaril/Semantics/MaurerExamples/Bit/Defs.lean) gives two
descriptions of the same memory.

| Component | Meaning in this example |
| --- | --- |
| `M` | The one-element type `Unit`. The address is `()`. |
| `B` | `Bool`. |
| `S` | All functions `Unit → Bool`. A state pairs such a function with admissibility evidence. |
| `O` | The range of `Bit.exec`. Each member is a function on states. |
| `A` | `.read`, `.flip`, `.set false`, `.set true`. |
| Interpretation | Each instruction names its operation and the reply cell `()`. |

`Bit.computer` ends at `O`. Its programs are lists of operations, with
functions identified extensionally. `Bit.machine` adds the last two rows.
The reply to an instruction is the value of its reply cell **after** the
operation. Lists execute from left to right.

```lean
module
import Silmaril.Semantics.MaurerExamples.Thms
meta import Silmaril.Semantics.MaurerExamples.Bank.Defs  -- enable #eval

open Silmaril.Semantics.MaurerExamples

example (s : Bit.State) :
    Bit.computer.run [Bit.operation .flip, Bit.operation .flip] s = s :=
  Bit.run_flip_flip s

example : Bit.machine.replies [.flip, .flip] (Bit.state false) = [true, false] :=
  Bit.replies_flip_flip _

#eval Bit.machine.replyDecide .flip (Bit.state false)  -- true
```

The abstract `reply` uses the Boolean existence proof. For evaluation,
`replyDecide` compares the post-step value with the encoding of `true`.
The [core theorem](../../Silmaril/Semantics/MaurerMachine/Thms.lean)
`Machine.replyDecide_eq` identifies the two when base equality is decidable.

## 2. Add into a register and test the result

[Bank](../../Silmaril/Semantics/MaurerExamples/Bank/Defs.lean) has memory
`Option Nat` and base `Nat`. Address `none` is a flag encoded as 0 or 1.
Address `some i` holds the natural number in register `i`. Arithmetic is
unbounded. Every instruction replies with the flag.

| Instruction | Effect |
| --- | --- |
| `.load i n` | Store the literal `n` at `i`. Preserve the flag. |
| `.add x y` | Add the value at `x` into `y`. Preserve the flag. |
| `.test i` | Set the flag to true exactly when `i` holds a nonzero value. |
| `.onFlag a` | Apply the bit instruction `a` to the flag. Preserve all registers. |

### Why infinite memory works

The [admissibility condition](../../Silmaril/Semantics/MaurerExamples/Storage/Defs.lean)
requires each state to have only finitely many nonzero registers. There is
no common bound on their indices. A write can add at most one index to
this finite set. A pointwise splice of two states can use only indices from
the union of their two sets and inherits one of the two legal flag values.
The two states can disagree only on those indices and the flag. These give
the [splice and finite-difference proofs](../../Silmaril/Semantics/MaurerExamples/Storage/Thms.lean).
The flag restriction holds for *every* admissible state, including initial states.

### Execute a program

Set register 0 to 3 and register 1 to 2. Add from 0 into 1 four times and
then test 1. The successive destination values are 5, 8, 11 and 14.
Only the final test changes the flag.

```lean
open Bank

private def start : State := state false (write (write zero 0 3) 1 2)

#eval (regs (machine.run (accumulate 0 1 4) start)).val 1  -- 14

example : machine.replies (accumulate 0 1 4) start = [false, false, false, false, true] :=
  (accumulate_spec 0 1 4 (by decide) start).2

#eval (regs (machine.run (accumulate 1 1 4) start)).val 1  -- 32
```

[The program theorems](../../Silmaril/Semantics/MaurerExamples/Bank/Thms.lean)
describe the whole final memory. For distinct registers, the result in
`y` is its initial value plus `k` times the initial value at `x`.
When both operands name `y`, each add doubles its value, giving the factor
`2 ^ k` in `accumulate_self_spec`. In both cases the other registers
are unchanged. The first `k` replies repeat the incoming flag. Even for
`k = 0` there is a final test. `run_accumulate_ops` gives the distinct-register
state result for the original four-tuple after mapping names to operations.

### What does addition depend on?

| Observation | Exact set | Theorem |
| --- | --- | --- |
| Cells the operation can change | `{some y}` | `add_outputRegion` |
| Inputs that can influence those changed cells | `{some x, some y}` | `add_inputRegion` |
| Inputs that can influence the Boolean reply | `{none}` | `add_reply_support` |

To witness either arithmetic dependency, compare the zero registers with a
bank containing 1 at just that operand. To witness the reply dependency,
change only the initial flag. The flag lies outside the operation's input
region because it cannot affect the sum. All three equalities allow `x = y`.

## 3. Translate programs and project results

Fix any register valuation `r`. [The embedding](../../Silmaril/Semantics/MaurerExamples/Defs.lean)
stores the bit in the flag over `r`. `includeBit r` lifts operations as
functions. `includeFlag r` sends each instruction `a` to `.onFlag a`.
The [execution laws](../../Silmaril/Semantics/MaurerExamples/Thms.lean) apply
to every finite word.

```lean
example (w : List Bit.Action) (s : Bank.State) :
    project (Bank.machine.run (w.map Bank.Action.onFlag) s) =
      Bit.machine.run w (project s) :=
  project_run w s
```

`run_onFlag` also shows that all the registers keep their initial values.
`replies_onFlag` identifies the entire reply list. Why restrict the program?
Two banks with the same flag can disagree at register 0. After `.test 0`
their flags can differ. No single operation on the initial bit can produce
both answers. `no_projection` rules out *any* computer homomorphism on the
whole bank with this state projection.

In the [execution categories](../../Silmaril/Semantics/MaurerMachine/Category/Defs.lean)
an arrow remembers its word and carries a proof of arrival. `flipLoop`
returns to its starting state, yet `flipLoop_ne_id` distinguishes it from
the empty path. `map_flipLoop` gives its image under the instruction functor.

Both embedding functors are faithful. Distinct paths between the same
endpoints remain distinct. The instruction functor fails to be full.
Loading register 0 with its current value makes a bank loop at an embedded
state, and no translated word contains a load. Finally, `include_interpret`
shows that interpreting names and translating programs commute as functors.

## Sources and verification

The original reference is W. D. Maurer, [*A Theory of Computer
Instructions*](https://doi.org/10.1145/321328.321334), JACM 13 (1966),
226–235. For the tuples, state laws, addition regions and post-step readout,
see J. A. Bergstra and C. A. Middelburg, [*On the Operating Unit Size of
Load/Store Architectures*](https://arxiv.org/abs/0711.0838v2), §§3–4,
pp. 5–8. The consulted [PDF](https://arxiv.org/pdf/0711.0838v2) has SHA-256
`1e101c483840c52566054acb49c44b9f97c61f008cd198fe684f669acd4de29b`.
The bit, register bank, programs and categorical comparisons are teaching
examples. They use finite straight-line words and make no claim about a
hardware ISA or the paper's strict load/store profile.

The [tests](../../Silmaril/Semantics/MaurerExamples/Tests.lean) check concrete
reductions and audit the transitive axioms of imported example declarations
against the three standard axioms in [policy.toml](../../policy.toml).

```sh
lake build --wfail +Silmaril.Semantics.MaurerExamples.Tests
lake env leanchecker --fresh Silmaril.Semantics.MaurerExamples.Tests
make check CHECK_TARGETS=+Silmaril.Semantics.MaurerExamples.Tests
```
