# Compiling λSSA and λRTL to Forth

The [compiler](Defs.lean) translates open terms and regions, including
nested, mutually recursive block tables, into the [Forth word
language](../Defs.lean). Its [correctness theorems](Thms.lean) compare
the independent [λSSA evaluation rules](../../../SSA/Isotope/LambdaSSA/Defs.lean)
with counted runs of the [Forth machine](../Effects/README.md).
See the [Forth project](../../../../docs/projects/forth/README.md) and
the [companion Forsp compiler](../../ForspControlCategory/README.md).

## Positional calling convention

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

[Category observations](Category/Observations/Thms.lean) identify the
same successful stores in the [open Forth tree](../Denotation/README.md)
and the Forth relational program functor. For a complete Elgot
interpretation, `Realizes.observed` assumes an iteration-preserving
map to powersets which agrees on primitive replies.

## Two translations of named λRTL

The two front ends make different state observable.

| Translation | Input | Observable result |
| --- | --- | --- |
| [Register operations](RTL/Thms.lean) | Initial register file in the world | Numbered label, atomic payload, entire updated file |
| [Positional normalization](Normalized/Thms.lean) | Packed input record and initial primitive state | Exit position, structured payload, updated primitive state |

The first uses [StatefulSSA](../../../SSA/LambdaRTL/StatefulSSA/Defs.lean)
for an arbitrary `Option` value algebra. `RTL.run_named` and
`RTL.run_graph_fuel` compare the two executable machines.
`RTL.graph_sat` reflects equations and inclusions of least mutable
outcomes when external label numbering is injective. The world retains
writes to every register, even those omitted from the payload.

The second uses [named graph normalization](../../../SSA/Isotope/Bridge/NamedFlat/Normalization/Operational/Thms.lean).
It versions mutable writes, elaborates a finite positional table,
destructures a record of input values and emits ordinary Forth code.
It projects away the final register file. It uses the
[shared encoding and packet convention](../../ForspControlCategory/Normalized/README.md)
to represent atoms, primitive state and opcodes in small types.
Only the proof uses the companion Forsp compiler to recover the
packet comparison at the common positional evaluator.

- `Normalized.compile?` can reject a graph. On acceptance, the
  environment must agree with the initial register file at the named
  inputs. `compiled_iff` then describes all successful Forth stores
  by finite mutable paths. `positional_at` uses the actual elaborated
  table. `append_iff` allows arbitrary Forth continuations.
- [Port composition](Normalized/Ports/Thms.lean) proves that every
  returned label fits the external table. `append_ports` passes the
  numbered exit, payload and primitive state to any realized port
  arrow, including a separately compiled SSA stage.
- [Institution comparisons](Normalized/Institution/Thms.lean) use
  admitted `Entry.RTL` representatives, a compatible stateful
  powerset model and legal input records. `sat_arrow` compares the
  actual typed positional arrows. `sat_eq_context` and
  `sat_le_context` characterize equality and refinement by success
  in **every** common Forth continuation, on any caller stack.
  They require no discipline of the continuation. `class_eq_iff`
  quantifies over canonical models. `behavior_reduct` handles
  commuting changes of opcode alphabet.
- [Primitive paths and effects](Normalized/Effects/Thms.lean) connect
  the open Forth tree to the same paths. `sat_embedded` requires
  a failure operation and a faithful iteration-preserving embedding
  of the source monad into stateful powersets. `log_runs` records
  ordered writer effects in the world.

## Limits

These comparisons observe finite success. Faults, blocking, divergence,
open event traces and step counts can differ. The structured dictionary
is a Lean function, with no assumption that its names fit a fixed
integer or text representation.

## Checks

The [examples](Examples/Thms.lean) prove a recursive countdown for
all initial counters and worlds, compare two forms of linking and
check malformed input, an invalid port, abort after an effect and
insufficient fuel by kernel reduction. [Register examples](RTL/Examples/Thms.lean)
exercise an overwritten register and a cyclic graph with a shadowed
label. [Normalized examples](Normalized/Examples/Thms.lean) cover
elaboration failure, arbitrarily long finite returns, an SSA
continuation, model-dependent equality and an impossible log order.

```sh
roots="Silmaril.Calculi.Forth.Control"
targets="+$roots.Examples.Thms +$roots.RTL.Examples.Thms +$roots.Normalized.Examples.Thms"
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
for m in Examples RTL.Examples Normalized.Examples; do
  lake env leanchecker --fresh "$roots.$m.Thms" || exit 1
done
```
