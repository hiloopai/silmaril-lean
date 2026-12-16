# Validate a loop that captures an enclosing SSA value

A loop inside an `scf.if` can use a bound computed in its arm and
a stride supplied to the parent. When moving the loop into an isolated
block, pass both values explicitly. Recomputing the bound on the
backedge can repeat an effect. Substituting another value of the same
type can change when the loop exits.

`Captures.lower` compiles every typed
[`SCF.IfWhile.Program`](../../../Silmaril/SSA/MLIR/SCF/IfWhile/Defs.lean)
to λ_iter. `lower_iff` preserves and reflects complete ordered observations
without assuming termination. `returns_iff` and `diverges_iff` connect
the compiled term to the original pure MLIR evaluator.

**Neel Krishnaswami** wrote the λ_iter calculus, action trees, iteration
laws, run systems and soundness proofs in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md), particularly
the source modules `lean/SSA/Tree/DaggerLaws.lean` and
`lean/SSA/Run/Sys.lean`. The earlier λSSA theory is by Jad Ghalayini
and Neel Krishnaswami, [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The closure conversion, ordered reading of SCF, comparison proofs and
range example here are new Silmaril work. They reuse the
[grouped MLIR compiler and trace machine](mlir-ssa-ordered-traces.md).

## Run the range example

The [native program](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Walk/Defs.lean)
takes three unsigned bytes and an enable bit. It uses the existing
`arith.addi` and `arith.cmpi ult` symbols and evaluator. With the
walk enabled, the arm computes `bound = base + length` once. Each
successful test sends the cursor and the parent stride to the body.
The body adds the stride and yields just the new cursor.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Thms

open Silmaril.MLIRSSA.Ordered.Loops.Captures
open Walk

def words : Silmaril.MLIR.Arith.Env Outputs → List Nat
  | .cons a (.cons b (.cons c .nil)) => [a.toNat, b.toNat, c.toNat]

#guard (program.run arith (args 10 3 2 true) 9).map words == some [14, 13, 10]
#guard (wrong.run arith (args 10 3 2 true) 9).map words == some [10, 10, 10]

example : ¬ SSA.Eqv (lower wrong) (lower program) := Walk.rejected
```

The results are the cursor, the bound and the original base.
`Walk.wrong` changes just one reference in `Enter.captures` from
`.here` (the sum) to `.there .here` (the base). Both references
have type `i8`. Instrumenting the evaluator with a call counter
gives the following **complete** execution of the correct program.

| Call | Operation | Result |
| --- | --- | --- |
| 1 | Add 10 and 3 to compute the bound | 13 |
| 2 | Test 10 < 13 | true |
| 3 | Add stride 2 to 10 | 12 |
| 4 | Test 12 < 13 | true |
| 5 | Add stride 2 to 12 | 14 |
| 6 | Test 14 < 13 | false |

`Walk.wrong_trace_iff` shows that the incorrect program computes the
sum but tests `10 < 10` and exits on call 2. The counter is an example
of an ordered handler. The native pure arithmetic has no mutable store.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Thms

open Silmaril.MLIRSSA.Ordered.Loops.Captures
open Silmaril.MLIRSSA.Ordered.Loops.Traces (Observation treeObserves target system)
open Walk

example (o : Observation counted (row Outputs)) :
    treeObserves (target counted (lower program) (input counted (args 10 3 2 true)) (0 : Nat)) o ↔
      o = expected :=
  Walk.trace_iff o

example : (system (total arith) (row Outputs)).Div
    (target (total arith) (lower program) (input (total arith) (args 10 3 0 true)) ()) :=
  (diverges_iff arith program _).2 Walk.diverges
```

Addition wraps modulo 256. This is a while loop with no positive-stride
or no-overflow precondition. For the second example the test stays
true at cursor 10. `Walk.diverges` proves failure to return at **every**
budget. Exhausting one budget would leave the question open.

## What gets captured?

In the native syntax each arm is straight-line or contains one while.
The loop sites have the following scopes, with newer bindings first.

| Site | Values available at entry |
| --- | --- |
| Arm setup | Parent inputs |
| Before the test | Loop state, selected captures, parent inputs |
| Body and arm tail | Condition payload, selected captures, parent inputs |
| Shared continuation | Results of the chosen arm, parent inputs |

The [converter](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Syntax.lean)
tracks each lexical reference through new binders. At the initial test
it constructs an explicit tuple of payload, captures and parent inputs.
A false test skips the body. Otherwise, one grouped feedback round
executes the body followed by the next test. This order reconciles a
pre-tested while with feedback that always runs its body at least once.
An exit uses the **last** condition payload. The two arms can have
different loop profiles. State, payload and capture tuples can be
empty, heterogeneous or contain repeated values.

`framePoint` pairs that tuple with the **current** store. `round_eq`
shows that backedges and successful exits preserve the original
lexical suffix, even as the payload and store change. Faults propagate
with the store from the fault reply. `feedback_eq` lifts the result to
least iteration using uniformity and naturality. No effect request is
introduced to copy a value, test an i1 or pass a tuple. Each original
operation binding still issues one request when reached.

## Validate another program

Import `Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Thms` and open
`Silmaril.MLIRSSA.Ordered.Loops.Captures`. Given a native program `p`,
use `close p` for executable grouped code and `lower p` for an actual
`SSA.Tm`. Both are independent of the model and fuel.
The [ordered interpretation](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Semantics.lean)
`native M p x s` reads the original syntax directly.

| Goal | Public theorem |
| --- | --- |
| Compare open action trees or possible observations | `close_eq`, `lower_tree`, `lower_iff` |
| Check an execution, resume after an event prefix or establish infinite raw machine steps | `machine_iff`, `path_iff`, `infinite_iff` |
| Test an independent λ_iter candidate in the same signature or compare two source programs | `candidate_iff`, `satisfaction` |
| Use an `SSA.Eqv` certificate or refute it with a distinguishing observation | `validate_candidate`, `validate`, `reject_candidate` |
| Forget the trace and retain all finite outcomes, including faults | `finite_eq` |
| Compare with the original pure SCF evaluator and its existing CF lowering | `pure_outputs`, `returns_iff`, `diverges_iff`, `cfg_returns_iff`, `cfg_diverges_iff` |

The [ordered theorems](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Compiler.lean)
accept any primitive relation `M : Loops.Model (Instr O)`. For an
`EStateM` handler `h`, use `Loops.deterministic (ordered h)`.
To execute, pass `close p`, `input M x` and the initial store to
`Traces.start M`, then call `Traces.poll`. The
[executable checks](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Checks.lean)
include the disabled arm, a zero-trip loop, wraparound and suspension.

One positive-width word occupies a port with `2 ^ width` possible
values. `pack_unpack`, `unpack_pack` and `input_surjective` justify
testing **all** compiled inputs. The trace records opcodes, operand
order, replies and stores. It distinguishes a disabled request, a
fault, a silent infinite tail and an infinite stream. Changing the
number of even pure arithmetic calls can invalidate a trace equation.
With `total ev` for the original scalar evaluator, the
[pure comparison](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Thms.lean)
forgets calls and compares returns at some SCF budget. The divergence
comparison uses totality to exclude blocking and determinism to
exclude a competing return. It does not equate SCF ticks with
grouped machine steps.

## Scope and reproduction

The capture result covers the whole `IfWhile.Program` grammar. Its
scalar primitives have one result. The regions themselves may yield
multiple values. The nested region shape is fixed by this grammar.
Arbitrarily recursive capturing regions, arbitrary dialect invocation
policies, nested native λSSA graphs and frontend parsing are outside
the result. Primitives are atomic, and traces hide internal control
step counts. The comparison gives no inverse compiler, general decision
procedure or equivalence of unrestricted institutions.

```sh
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Checks
lake build --wfail +$m
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
