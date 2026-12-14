# Compiling positional λSSA to Forth

The [compiler](Defs.lean) translates open terms and regions, including
nested, mutually recursive block tables, into the [Forth word
language](../Defs.lean). Its [correctness theorems](Thms.lean) compare
the independent [λSSA evaluation rules](../../../SSA/Isotope/LambdaSSA/Defs.lean)
with counted runs of the [Forth machine](../Effects/README.md).
See the [Forth project](../../../../docs/projects/forth/README.md) and
the [companion Forsp compiler](../../ForspControlCategory/README.md).

## Calling convention

| Code | Required stack prefix | Result prefix on success |
| --- | --- | --- |
| `openCode (term a)` | none | `val y` |
| `openCode (region r)` | none | `jump k y` |
| `entry r` | `val x` | `jump k y` |
| `compile a` | `jump i x` for a valid entry `i` | `jump k y` |

All four interfaces preserve the remaining stack. Locals shadow a
read-only ambient environment. A jump into a local block binds its
payload at slot zero above the table's captured locals. A jump out
of the table subtracts its arity from the label. Each block restores
its caller's frame before the next dispatch.

This dialect uses structured dictionary names containing finite Forth
code. Lookup of a loop name supplies a conditional and a recursive
call to the same name. The machine executes branches and calls.
Structural primitives only manipulate stack data. Each `invoke` asks
for one source operation on one value and the current world.

## What the proofs compare

- `term_iff`, `region_iff`, `entry_iff` and `compile_iff` characterize
  **every** successful final store. `Exact` requires precisely the
  specified successful primitive replies. The relational specification
  allows partial, nondeterministic operations. The executable handler
  reports an invalid operand for an undefined operation.
- [Recursive reflection](../../../Proofs/Calculi/Forth/Control/Loop.lean)
  uses the [counted inversions](../Effects/Success/Thms.lean) to
  extract a strictly shorter run on each back edge. No termination
  hypothesis or fixed fuel bound is needed.
- In the [program category](Category/Thms.lean), objects count ports
  and arrows are program-definable relations on label, argument and
  world. `Realizes` requires exact behavior on every stack suffix.
  `Bounded` requires all successful exits to fit the output interface.
  `compile_link` equates compiling the linked CFG with appending its
  separately compiled stages. The second stage consumes the label
  and payload, sees the updated world and starts with fresh locals.
  `compiler` is faithful on this semantic quotient and commutes with
  relational interpretation.
- [Opcode maps](Alphabet/Thms.lean) rename code inside dictionary
  names. The [institution comorphism](Institution/Thms.lean) translates
  SSA equations and inclusions into [Forth sentences](../Institution/README.md)
  under profiles preserving structural words. Public opcodes may
  alias. `valid_iff` uses a concrete profile for every native model.
  `Profile.ports_eq`, `ports_le` and `link_eq` connect satisfaction
  to the arrows and composition of the program category.

These comparisons observe finite success. Faults, blocking, divergence,
open event traces and step counts can differ. The structured dictionary
is a Lean function, with no assumption that its names fit a fixed
integer or text representation.

## Checks

The [examples](Examples/Thms.lean) prove a recursive countdown for
all initial counters and worlds, compare two forms of linking and
check malformed input, an invalid port, abort after an effect and
insufficient fuel by kernel reduction.

```sh
lake build --wfail +Silmaril.Calculi.Forth.Control.Examples.Thms
make check CHECK_TARGETS='+Silmaril.Calculi.Forth.Control.Examples.Thms'
lake env leanchecker --fresh Silmaril.Calculi.Forth.Control.Examples.Thms
```
