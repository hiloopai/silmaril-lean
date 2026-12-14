# Finite typed Forth to λSSA

[Forth project](../../../../docs/projects/forth/README.md) ·
[Stack typing](../Typed/README.md) ·
[Open Forth denotation](../Denotation/README.md) ·
[Premonoidal semantics](../Premonoidal/README.md) ·
[λSSA to Forth](../Control/README.md)

[ToSSA.compile](Defs.lean) uses `Typed.Finite.fold` to produce an
[Isotope positional λSSA term](../../../SSA/Isotope/LambdaSSA/Defs.lean).
The input certificate carries the bodies found in the source dictionary,
including both arms of every branch. A call compiles to its expanded body.
There is no runtime dictionary lookup in the term. The compiler requires
a finite expansion of the code being compiled. Unused dictionary entries
can be recursive.

## Try it

[Integer.compile?](Integer/Defs.lean) reuses the batch parser and
`Typed.Integer.expand`. It returns an output shape and a λSSA term.
[Integer.run?](Integer/Model.lean) runs that term with the existing
integer primitives. Stacks are top first.

```lean
import Silmaril.Calculi.Forth.ToSSA.Integer.Model
open Silmaril.Calculi.Forth.ToSSA

#eval Integer.run? ": sq dup * ; sq" [6, 7]       -- some [36, 7]
#eval Integer.run? ": s if 1 else 2 then ; s" [0] -- some [2]
#eval Integer.run? "1 swap"                        -- none
```

By default each input has number sort and the expansion depth is the
number of dictionary entries. An explicit input shape is checked against
the supplied values. The checker requires matching branch outputs,
distinguishes numbers from canonical comparison flags and excludes
division. Rejection can also indicate a parse error, insufficient depth
or an ill-shaped stack. It does not imply divergence or failure in the
untyped interpreter.

[Integer.compile_correct](Integer/Thms.lean) gives exact typing and a
successful run on **every** input of the accepted shape. The possible
successful outputs of the original text interpreter over all fuel
budgets form a singleton containing that result. `Integer.run_sound`
needs only a successful run of the compiled text.

## How a stack becomes a term

Slot zero holds the stack. For example, `[a, b]` becomes
`(atom a, (atom b, unit))`. `stackTy` gives the corresponding product
type. The compiler emits the following [term constructors](Defs.lean).

| Forth operation | λSSA code |
| --- | --- |
| Empty code | Read slot zero. |
| Literal | Apply a literal opcode to unit and pair its result with the stack. |
| Primitive | Split the declared input prefix from the tail with pair eliminations, apply one opcode to the prefix, and join the output prefix to the saved tail. |
| Sequence | Bind the first result with `let₁` and enter the second term. |
| Branch | Pop the flag, test it and use `case` on a sum of units. Bind the remaining stack at zero for the selected arm. |

The opcode interface carries only literals, flag sorts and individual
primitives with their declared effects. The compiler supplies all control
flow and stack wiring. `compile_typed` works in any ambient context.
`compile_frame` gives identical term syntax when a suffix is added to
the typing derivation. `compile_seq` and `execute_seq` give syntactic
and semantic composition in source order.

## Which interpretations agree?

- [Monadic agreement](Thms.lean) equates the existing λSSA
  `Erasure.term` computation with `encode <$> f.denote test h x`
  for any lawful monad, any fallback and any environment holding the
  encoded input at zero. [Compatible](Model.lean) requires pure
  literals and flag tests. For each primitive profile and input prefix,
  a single monadic reply must account for the opcode result and the
  Forth handler on **every** suffix, restoring the suffix on return.
  Preserving only the shape would let a handler overwrite a saved cell.
- [assignment](Assignment.lean) checks operands using decidable cell
  predicates. [assignment_compatible](Kleisli.lean) constructs the
  agreement proof for premonoidal prefix handlers. `kleisli_agreement`
  identifies the result with the premonoidal Forth arrow applied to the
  input. `execute_frame` preserves both effects and the added suffix.
  The categorical comparison is specialized to Kleisli models.
- `tree_agreement` applies to λSSA's weak interaction trees and the
  finite Forth fold with compatible primitive trees. It makes no claim
  that the two unhandled instruction alphabets or step counts coincide.
- `eval_id_iff` compares pure execution with the independent Forth
  call/return machine. `eval_except_iff` and `run_except_iff` preserve
  and reflect successful stacks and exact faults when `ModelsExcept`
  identifies each concrete primitive reply with the typed handler's
  reply. The latter theorem quantifies over machine fuel.
- [ssa_eval_iff](RoundTrip/Thms.lean) compares the two big-step relations
  using the graph of successful replies and a unit world.
  [roundTrip](RoundTrip/Defs.lean) passes the term to `Control.entry`
  at exit zero. `roundTrip_iff` and `roundTrip_run_iff` characterize
  every successful final store, including the packed result, label and
  untouched suffix. The option-valued reverse handler can lose the
  original fault tag. This is a result comparison, with no syntactic inverse claimed.

## Stateful effects, faults and open trees

The [effectful comparison](Effectful/Thms.lean) runs the **same term**
in `StateT W (ExceptT E m)`. The base monad can have type
`Type → Type v`. A successful result contains the packed stack and
updated world. On failure, `report : Fault → Effects.Store A W → E`
selects the error payload.

[Effectful.Encodes](Effectful/Defs.lean) relates one raw machine
primitive to its typed implementation, including the observation of
each fault. `Compatible` relates that implementation to one λSSA
opcode. The error payload and the effects producing it may depend on the
declared prefix and current world. They must be independent of the saved suffix.
For example, a primitive that clears the stack on error can report
its entire final store. If it leaves an arbitrary unknown tail in
that store, it can instead report just the fault tag and final world.

| Assumptions | Results |
| --- | --- |
| Lawful base monad | `execute_agreement` equates the target action with the observed raw fold. `runM_agreement` compares the open machine at any budget of at least `f.cost + 1`. `coherent` allows different sort alphabets and certificates implementing the same raw code, handler and observation. |
| Exact support for pure and bind | `exec_iff` and `tree_returns_iff` characterize every possible observation by a finite source run or tree path. With `report := Prod.mk`, `full_exec_iff` preserves and reflects each reply, including the entire store on failure. |
| Lawful complete Elgot base monad | `code_agreement` and `fold_tree_agreement` identify λSSA execution with the observed unbounded code denotation and the interpreted open request tree. `code_frame` permits an added suffix without recompilation. |

For a handler satisfying [Typed.Open.Encodes](../Typed/Interpretation/Defs.lean),
the `safe_*` theorems use `StateT W m` directly. In the fallible model,
[`kleisli_code_frame`](Effectful/Kleisli.lean) evaluates the arrow on the prefix, then restores
the suffix on success. This categorical specialization uses
`m : Type → Type`.

A reported fault is a terminal reply. If the target has **no**
possible result, `no_result_blocks` proves the source tree can reach
an unanswered request under the induced primitive relation. With
`Option`, `optional_blocks_iff` proves the converse. Nondeterminism
allows other paths to return. The [finite source bound](../Typed/Interpretation/Elgot.lean)
rules out an infinite dispatch path. These results do not classify
divergence inside a primitive or equate unhandled events across languages.

The [denotational round trip](Effectful/RoundTrip.lean) uses
[Control.Denotation.minimal](../Control/Denotation/README.md) as the
reverse instruction handler. `roundTrip_code` preserves the observed
computation through both compilers. Success returns at exit zero above
the caller's stack. Failure propagates in `ExceptT E m`, outside the
reverse Forth machine's reply type. This result requires lawful Elgot
iteration for both `m` and `ExceptT E m`. The library supplies the
latter instance for `m : Type → Type`. `roundTrip_returns_iff` connects
the resulting observations to the original open machine's finite runs.

The [metered example](Effectful/Examples/Thms.lean) branches and
duplicates twice. Zero credit blocks. One or two credits lead to a
fault that clears the stack and adds one credit. Three suffice for
success. A list-valued gate offers both replies at each request and
produces one success and two distinct faulting stores. `lowered_choices`
proves the round-trip result for any set of permitted replies at each
credit balance.

## Check

[Examples](Examples.lean) exercise shadowing, branch selection, tail
preservation, noncommuting state effects, rejected programs, malformed
operands and a failing primitive. They also run both compilers and prove
that a suffix-overwriting primitive has no compatible assignment.
Import `ToSSA.Defs` or `ToSSA.Integer.Defs` for compilation alone.

```sh
N=Silmaril.Calculi.Forth.ToSSA.Examples
E=Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Thms
lake build --wfail "+$N" "+$E"
make check CHECK_TARGETS="+$N +$E"
lake env leanchecker --fresh "$N"
lake env leanchecker --fresh "$E"
```
