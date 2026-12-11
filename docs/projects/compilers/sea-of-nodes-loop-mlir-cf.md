# A pure Sea of Nodes loop in typed MLIR CF

Import `Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms`. The input is an
actual `Loop.Graph` with word-valued captures, carried values, and one word
result. `Bank.lower` emits a typed bank and `lower` is its single-latch
specialization. The ordered producer tables use scalar constants, flag-free
addition, subtraction and multiplication, and signed and unsigned less-than.
The lowering reuses the scalar producer-name table. A comparison produces an
`i1` consumed by `cf.cond_br`.
[Source and lowering](../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Defs.lean) ·
[Scalar producer bridge](../sea-of-nodes-mlir.md)

`lower` constructs an intrinsically typed `MLIR.CF.Cfg` with these blocks.

| Block | Target action |
| --- | --- |
| Entry | Run the preheader producers and pass the entry Phi operand to the header. |
| Header | Run the header producers. The true edge carries the backedge Phi operand to the header. The false edge carries the return-wire value to exit. |
| Exit | Return the singleton exit argument. |

Captured inputs remain in scope. MLIR places the latch before the captures
in the header's environment, while the source puts it after the captures.
The typed name table resolves each reference in the target's order. Header
producer values stay local to the header and cross a block boundary only
as edge operands.
[Existing CF scopes and evaluator](../../../Silmaril/SSA/MLIR/CF/Basic/Defs.lean)

`lower_run` relates a budget of `b` source backedges to `b + 3` target
blocks. The allowance covers entry, up to `b` continuing header activations,
the final header test, and exit. `lower_returns_iff` preserves and reflects every finite
return across all budgets. `lower_denotePart` uses the existing embedding
into `CF.SwitchAssert` and its checked partial denotation. It identifies
the result with the native `Part` mapped to a singleton returned tuple,
with the same domain. The basic CFG embedding's terminal outcomes are
returns. `lower_diverges_iff` identifies divergence with an undefined
source result.
[Bridge theorems](../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Thms.lean) ·
[Partial CFG denotation](../../../Silmaril/SSA/MLIR/CF/SwitchAssert/Denotation/Thms.lean)

```lean
module
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF
open Silmaril.MLIR.Arith (Env Width)

example {Γ : List Width} {carried result : Width}
    {entrySigs headerSigs : List (List (Silmaril.SSA.SeaOfNodes.Diamond.Ty Width))}
    (g : Program Γ carried result entrySigs headerSigs) (input : Env Γ) :
    (lower g).Diverges evalOp input ↔
      ¬ (g.denote model (Silmaril.SSA.SeaOfNodes.MLIR.sourceInputs input)).Dom :=
  lower_diverges_iff g input
```

The regression initializes the latch to `seed + 1`, adds `increment` while
the latch is unsigned-less-than `limit`, then returns `latch + seed`.
At seed 2, limit 5 and increment 1, the CFG returns 7 in five blocks.
At seed 4 and limit 5 it exits immediately and returns 9. With increment 0
and seed 2, the invariant keeps the latch at 3, so every finite budget is
exhausted and the target's partial result is `Part.none`.
[Checked example](../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Regression.lean)

The proof concerns the repository's typed pure CF fragment with fixed-width bit
vectors, its executable CFG, and its partial semantics.
[MLIR ControlFlow dialect](https://mlir.llvm.org/docs/Dialects/ControlFlowDialect/)

## Header Φ readback

Import `Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Thms`
and use `Bank.Phi.readRows g` to inspect the two header arrivals of
`Bank.lower g`. The entry index selects the preheader's unconditional
branch. The backedge index selects the header's true slot. They remain
distinct occurrences even though both target the header. The false slot
transfers the result to the separate exit block.
[Readback API](../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Thms.lean)

`rows.view` transposes the typed operands into a `PhiView` table.
`rows.edge_is_actual` proves that readback recovers the exact CF
label and ordered operand list in each predecessor's post-body scope.
`rows.entry_frame` and `rows.backedge_frame` identify the recovered
packets with the native initial bank and taken feedback bank.
The view covers the two incoming header edges of this emitter.

The mixed-width fixture reads `(2 : i8, 11 : i16)` at the preheader
and `(3 : i8, 19 : i16)` after one backedge. The next header test
exits with `19`.
[Checked fixture](../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Regression.lean)

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Regression
```

### Executing the recovered columns

Import `Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Thms`.
`rows.enter` executes the emitted preheader producers and reads the
entry column. `rows.headerStep?` evaluates the emitted header producers
and guard, then reads the feedback column on true or evaluates the
original CF exit edge on false. Column reads use one predecessor
environment for all operands.

`rows.run_eq input fuel` proves that `rows.run input fuel` agrees with
the original emitted CFG at every block budget, including exhaustion.
The exit block uses its own unit of fuel. `rows.run_backedges` gives
the native backedge-budget form. In the mixed-width fixture, two
blocks remain after the taken latch. Passing the entry packet there
exhausts the budget instead of returning `19`.
[Execution laws](../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Execution/Thms.lean) ·
[Runnable regression](../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Regression.lean)

### Comparing finite returns with numbered θ

`rows.returns_iff_theta input value` compares the actual Φ-driven CF
run with `g.lowerTheta.run` at a fixed returned word. Both emitters
start from the same native `Bank.Program`. The CF input is `Env Γ`
and θ receives `sourceInputs input` in the runtime induced by
`Loop.MLIR.CF.model`. The shared profile has word-valued captures
and carried arguments at arbitrary positive widths, a predicate
guard, and a single word result. The native entry and feedback
columns determine the carried bank.

The theorem has a CF block-fuel witness on one side and a numbered
θ bound on the other. In the mixed-width fixture, one feedback
updates the byte counter and the halfword payload. CF returns
`19` at fuel `4`, and θ returns `19` at bound `2`. Both
executions exhaust their respective one-below budgets.
[Finite-return bridge](../../../Silmaril/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Theta/Thms.lean) ·
[Runnable regression](../../../Silmaril/Proofs/SSA/SeaOfNodes/Loop/MLIR/CF/Phi/Regression.lean)

## Two-backedge quad loop

`TwoBackedges.MLIR.CF.Phi.readRows` reads three terminators from the
emitted five-block source table. The external preheader represents
source block `0`. The two feedback blocks retain source labels
`3` and `4`. All three predecessors use their sole unconditional slot
to reach header `1`, and each has a separate `PhiView` column.
`rows.edge_is_actual` recovers the entire typed edge, preserving the
ordered register widths. `rows.feedback_bank` relates each decoded
column to its side's native post-assignment bank.
[Two-backedge API](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Thms.lean)

`rows.run` evaluates the entry and selected feedback columns after the
respective predecessor's producers. The emitted header, dispatch and
return blocks execute directly. Each visit consumes one unit of CF block
fuel. `rows.run_eq` proves equality with `(lower p).run` for every typed
input and budget, including exhaustion. `rows.runFrom_dispatch` accounts
for the two visits from dispatch to the next header and identifies the
bank supplied by the selected column.
[Execution laws](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Execution/Thms.lean)

`rows.returns_iff_numbered input value` compares the Φ runner with the
existing `TwoBackedges.Numbered.lower p` on the same original program.
CF receives `encodeValues input`, and the numbered graph receives `input`
in the RVSDG model induced by the same word operations. A finite CF block
budget returns the singleton word `value` if and only if some finite θ
bound returns that word. The proof uses both lowerings' finite-return laws
for the same native run.
[Finite-return bridge](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Numbered/Thms.lean)

The fixture carries two predicate bits, an `i8` byte, and an `i16`
halfword. The Φ runner and emitted CF return `19` and `33` along the two
dispatch paths at six visits. Zero and five visits exhaust their block
budgets. The numbered graph returns the same words at θ bound one and
exhausts bound zero on both inputs.
Substituting the other feedback packet at the common header changes
the return from `19` to `33` at the same continuation budget.

### Partial denotation of the original loop

`Program.denote m input` evaluates the typed preheader and applies the
existing partial Elgot iteration to `Program.step`. Each iteration evaluates
the header assignments, then either returns the selected register or dispatches
to the selected feedback block and continues with its updated bank.
`Program.mem_denote_iff_native` proves that a value belongs to this partial
denotation exactly when the original five-block runner returns it at some
finite budget from the same bank. The native runner spends one visit at
entry, one at the returning header and three per taken backedge.
[Iteration API](../../../Silmaril/Semantics/Elgot/Thms.lean) ·
[Native adequacy](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/Denotation/Thms.lean)

For the mixed-width word model, `mem_denote_iff_readRows` identifies the
runner produced by reading the actual emitted Φ columns.
`mem_denote_iff_numbered` carries the same word and input bank to the
original numbered RVSDG. These are finite-return laws with independent CF
and θ bounds.
[Φ and RVSDG adequacy](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Denotation/Thms.lean)

`Program.denote_eq_none_iff` characterizes undefined denotation by
exhaustion at every native budget. Both terminating fixture inputs have
defined denotations even though four native visits and five Φ visits exhaust
their respective budgets. Replacing the feedback assignments by empty blocks
makes each input bank recur unchanged with the continuation predicate true.
An invariant of the typed transfer proves that these executions have
undefined denotations.
[Checked fixtures](../../../Silmaril/Proofs/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Regression.lean)

### Partial denotation of the typed CFG

`GCM.Execution.denoteFrom` runs partial Elgot iteration on `evalAt`, the same
one-block transfer used by the CFG execution prefixes. It keeps the external
input fixed and iterates over the anonymous entry or a successor frame carrying
its label and typed arguments. `mem_denote_iff_run` and
`mem_denoteFrom_iff_runFrom` identify membership of the full typed result with
a finite native return from the same entry or frame.
[Definition](../../../Silmaril/SSA/SeaOfNodes/GCM/Execution/Denotation/Defs.lean) ·
[Adequacy laws](../../../Silmaril/SSA/SeaOfNodes/GCM/Execution/Denotation/Thms.lean)

The CFG provides a block for every label, and its evaluator always branches
or returns. Each bounded `none` is exhaustion. Undefined denotation means
every finite budget is exhausted, equivalently there is an infinite sequence
of taken typed edges. The laws are independent of label cardinality or a
finite inventory. The fixture uses a natural-number family of loop labels
and a differently typed return label. One input takes a backedge and returns
both result fields after four visits, while changing the input bit makes the
same CFG loop indefinitely.
[Checked fixture](../../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/Execution/Denotation/Regression.lean)

For TwoBackedges, the entry and site equations identify the emitter's transfers
with the source blocks and their complete typed destination frames. A source
return passes its word to the synthetic CF return block, whose next transfer
returns the singleton environment. `denote_lower_eq` equates the generic
denotation of the emitted CFG with the native denotation mapped into that
singleton environment.
[Transfer and denotation bridge](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Denotation/Thms.lean)

### Comparing finite returns with coloured Petri firing

`rows.returns_iff_petri input word` compares the Φ runner with the coloured
net of `TwoBackedges.Numbered.lower p`. A finite CF block budget returning
`word` exists exactly when a finite sequence of firings from the original
graph's initial marking completes with the singleton packet containing
`word`. The CF runner receives `encodeValues input` and the net receives the
same typed input bank in the model induced by the same word operations.
[Finite-return laws](../../../Silmaril/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Petri/Thms.lean) ·
[Coloured firing semantics](rvsdg/semantics/rvsdg-nested-petri.md)

`rows.returns_iff_linked_petri success input word` gives the same comparison
with the actual graph returned by `EntryGuard.compile p facts`. The
compilation-success premise identifies the linked graph for the same source
program. The compiler's finite-return law handles both the specialized child
and the original fallback, so the equivalence holds for every input bank.
[Linked entry-guarded net](rice-loop-sccp-guarded-petri.md)

On the mixed-width fixture, certified traces from the existing firing
enumerator complete with `19` on true and `33` on false. The original net
takes 12 firings on each tested trace. The linked net takes 15 on the
specialized true route and 18 on the original false route. Both Φ runs
return after six block visits.
[Runnable regression](../../../Silmaril/Proofs/SSA/SeaOfNodes/Quads/Loop/Tail/TwoBackedges/MLIR/CF/Phi/Regression.lean)

```sh
lake build --wfail \
  +Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Petri.Thms \
  +Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Regression
```

## Signed i64 operations shared with RTL

The bank emitter maps subtraction to flag-free `arith.subi` and signed
less-than to `arith.cmpi slt`, preserving operand order. `subi_eq_rtl` compares
the wrapped `i64` result directly. `cmpiSlt_eq_rtl` compares the `i1` result
zero-extended to RTL's predicate word. `exec_subi` and `exec_cmpiSlt` use real
RTL.SSA frame reads and preserve the entire memory. [RTL agreement][rtl-word-ops]
· [Pinned Arith operation definitions][arith-ops]

```lean
import Silmaril.Machine.SeaOfNodes.Loop.RTL.MLIR.CF.Thms

open Silmaril.Machine.SeaOfNodes.Loop.RTL.MLIR.CF
open Silmaril.Machine.Lir (Binop Word)
open Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF (evalOp)

example (lhs rhs : Word) :
    (Binop.cmp .lts).eval lhs rhs =
      some ((evalOp cmpiSlt (.cons lhs (.cons rhs .nil))).setWidth 64) :=
  cmpiSlt_eq_rtl lhs rhs
```

The emitted two-field bank checks the exact header operands and branches.
It continues on `-1 < 0`, passing the updated and old words, and exercises
wrapping across the signed boundary in both directions. The resized feedback
family uses this arithmetic together with typed dispatch arguments and
a checked packet readback at each positional RTL edge.
[Checked regression][signed-regression] · [Typed dispatch transport][cf-dispatch]

```sh
make check CHECK_TARGETS='+Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms +Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Regression +Silmaril.Proofs.SSA.SeaOfNodes.MLIR.Regression +Silmaril.Proofs.Machine.SeaOfNodes.Loop.RTL.MLIR.CF.Regression'
SILMARIL_REPLAY_MODULE=Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
```

[rtl-word-ops]: ../../../Silmaril/Machine/SeaOfNodes/Loop/RTL/MLIR/CF/Thms.lean
[signed-regression]: ../../../Silmaril/Proofs/Machine/SeaOfNodes/Loop/RTL/MLIR/CF/Regression.lean
[cf-dispatch]: sea-of-nodes-guarded-feedback-rows-rtl.md#live-header-values-in-mlir-cf
[arith-ops]: https://github.com/llvm/llvm-project/blob/4434dabb69916856b824f68a64b029c67175e532/mlir/include/mlir/Dialect/Arith/IR/ArithOps.td
