# Validate captures across nested MLIR loops

An inner loop can read a stride from the parent, an end position
computed once in the outer setup, and a bound recomputed at each
outer visit. Closing over the wrong bound can leave the final result
unchanged. This guide shows how to detect that error using the order
and arguments of primitive calls.

**Neel Krishnaswami** wrote the λ_iter calculus, soundness proof,
action trees and iteration laws in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) and the
source sections `lean/SSA/Tree/DaggerLaws.lean` and
`lean/SSA/Run/Sys.lean`. The earlier λSSA theory is by Jad Ghalayini
and Neel Krishnaswami, [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The recursive SCF grammar, closure conversion, comparisons and clients
below are new Silmaril work.

## Which syntax?

The native [scalar conditional](mlir-ssa-ordered-captures.md)
supports one while per arm. The public
[indexed MLIR term](../../../Silmaril/SSA/MLIR/Institution/Defs.lean)
supports recursive regions, but a body sees only its parameter list.
The [recursive SCF extension](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Defs.lean)
uses the existing scalar operands, SSA references and terminators.
It makes lexical scope explicit in the types at every nesting depth.

| Entry point | When to use it |
| --- | --- |
| `embed p` | Start from an existing `SCF.IfWhile.Program`. |
| `Block O Γ k` | Author a recursive region. Its input context is `Γ`, its terminator kind is `k`, and its scalar opcodes are in `O`. |
| `close c`, `lower c` | Generate executable grouped MLIR or a λ_iter term from a block with a yield. |
| `Indexed.quote c`, `Indexed.decode t` | Convert between the recursive grammar and ordinary isolated MLIR terms of the generated signature. |
| `Indexed.equation c d` | Ask whether two programs have the same possible ordered observations at every input and initial store. |

## A capture error that preserves the result

The [chunked walk](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Chunks/Defs.lean)
uses the public unsigned byte arithmetic. Its control flow is
equivalent to the following pseudocode, with addition modulo 256.

```text
if enabled:
    end = base + length
    cursor = base
    while cursor < end:
        bound = min(cursor + chunkSize, end)
        inner = cursor
        while inner < bound:
            inner = inner + stride
        cursor = inner
    return cursor
else:
    return base
```

The minimum is a conditional in the inner setup. The inner body
finds the parent stride below four more recent slots, two cursors
and two saved bounds. The actual operand can be written as follows.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms

open Silmaril.MLIR
open Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk (Op i8)
open Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

def advance : Block Op Chunks.Inner (.yield Chunks.Byte) :=
  let stride : Arith.Var Chunks.Inputs i8 := .there (.there (.there .here))
  .letOp (.addi i8) (.cons .here (.cons (SCF.For.weakenVar stride [i8, i8, i8, i8]) .nil))
    (.done (.yield (.cons .here .nil)))

example : advance = Chunks.advance := rfl

example (p : SCF.IfWhile.Program Op Chunks.Inputs Chunks.Byte) :
    Chunks.program ≠ embed p := Chunks.outside p
```

For base 10, length 3, size 2 and stride 1, the features that
distinguish the programs are visible in the trace.

| Inner bound selected | Outer visits executing the body | Primitive calls | Returned byte |
| --- | ---: | ---: | ---: |
| The minimum, first 12 then 13 | 2 | 16 | 13 |
| The outer end 13 on both branches | 1 | 12 | 13 |

`Chunks.trace_iff` specifies the **only** complete observation of
each program at this input. With the pure evaluator, `Chunks.outcome`
proves that their finite result sets are equal there. The distinguishing
input refutes the universal trace equation, even though the mistaken
capture has the right width.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Thms

open Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

#guard Chunks.visits.length == 16
#guard Chunks.singleVisit.length == 12

example : ¬ (Indexed.equation Chunks.program Chunks.wrong).Holds
    (Indexed.model Chunks.model) := Chunks.rejected

example : ¬ SSA.Eqv (lower Chunks.program) (lower Chunks.wrong) :=
  Chunks.inequivalent
```

The [executable checks](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Checks.lean)
decode the indexed syntax and run the grouped machine with a call
counter. They also exercise a disabled arm, zero trips, wraparound and
suspension. A finite polling budget cannot establish divergence.

## How regions execute

Import `Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Thms`.
The namespace is `Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive`.
Every subregion in the following table can contain more control.

| Constructor | Scope and order |
| --- | --- |
| `.done t` | Read a native yield, condition or loop entry in the current lexical scope. |
| `.letOp op xs next` | Issue one request. On success prepend its scalar result to the scope. |
| `.letIf test yes no next` | Execute only the selected arm. Prepend its yielded tuple to the original scope at the join. |
| `.letWhile setup before after next` | Setup selects state and saved values. Test before the first body. Pass the test payload to the body on true or the continuation on false. Each body yields fresh state. |

Loop scopes have the order `(arguments ++ saved) ++ parent`. The
state and condition payload can have different types and lengths.
The [interpreter](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Semantics.lean)
uses lexical environments and least iteration. The
[compiler](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Syntax.lean)
tracks local and saved references separately. Each feedback body
receives a closed tuple. On a backedge only the argument prefix
and mutable store change. On the next outer visit, inner setup
runs again and constructs a fresh closure.

`close_eq` and `lower_tree` equate open action trees. The proof
checks the continuation under arbitrary extensions of the saved
scope and transports least iteration along the closure map.
`lower_iff`, `machine_iff`, `infinite_iff` and `finite_eq` use
the [existing ordered trace machine](mlir-ssa-ordered-traces.md).
`candidate_iff` compares independent λ_iter syntax. For embedded
programs, `embed_eq` and `embed_lower` agree with the earlier
compiler. `embed_returns_iff` and `embed_diverges_iff` recover the
native SCF fuel semantics for total deterministic scalar operations.

## What the indexed institution observes

Import `Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Thms`.
The [signature](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Indexed/Defs.lean)
uses one input packet per body. Its sorts specify the context or
terminator. A packet holds a heterogeneous tuple and the current
store. Branch and loop operations have three and four ordered
callbacks respectively. Continuations occupy real region slots.
No symbol contains a subprogram.

The [model](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Indexed/Model.lean)
is total because a computation is an action tree, which can represent
nonreturning behavior. The final `observe` operation takes its set of
possible complete observations. The [decoder](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Captures/Recursive/Indexed/Read.lean)
works on arbitrary well-typed indexed terms at these interfaces.
Only the input variable can supply a packet. This fact lets the
decoder reconstruct the lexical reference at every nested binder.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Thms

open Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

example {O : Silmaril.MLIR.Pure.OpSignature} {Γ : Ctx} {k : Kind}
    (t : Indexed.Body O (Γ, k)) : Indexed.quote (Indexed.decode t) = t :=
  Indexed.quote_decode t
```

| Question | API in `Recursive.Indexed` |
| --- | --- |
| Are both raw syntax round trips exact? | `bodies` and `programs` are equivalences for computations and observations. |
| Does the isolated interpretation compute the lexical semantics? | `run_quote` handles every terminator. `observe_eq` gives all λ_iter observations. |
| Does a native MLIR equation hold? | `raw_iff` starts with arbitrary observation terms. `satisfaction` starts with recursive programs. `holds_of_eqv` accepts a λ_iter certificate. |
| Can I rename opcodes? | `rename_id`, `rename_comp`, `quote_map`, `decode_map`, `equation_map`, `reduct_iff` and `renamed_iff` use the original signature maps and model reducts. Mapped traces use the target opcode alphabet. |
| Can I use binary, indexed or mixed SSA presentations? | `presented_iff` applies the [existing isolated-region comparison](../../../Silmaril/Calculi/IndexedKrishnaswami/Regions/Presentation.lean) to the packed model. Pure SSA exits carry observation sets as values. |

## Limits and verification

The raw equivalences fix the generated signature and one input
packet. They do not cover all MLIR dialects or identify their model
categories with ordered machine models. Arbitrary indexed models
need not follow SCF's invocation policy. The executable lowering and
the interpretation as a pure equation have different roles. The
former emits calls and control flow. The latter compares their
observations as mathematical values.

The ordered model allows disabled, faulting and nondeterministic
atomic requests. Traces hide internal step counts. A tagged fault
retains its outgoing store. No termination, progress or fairness
assumption is made. This is typed scalar structured control. Textual
MLIR, frontend validation, arbitrary CFGs, native λSSA graph
execution and external runtimes are outside the result.

```sh
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Checks
lake build --wfail +$m
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
