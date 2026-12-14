# Effectful Forth

This topic separates the [original Forth machine](../Defs.lean) into fixed
control rules and an interpretation of primitive requests. It keeps the
existing `Word`, `Code`, `Dictionary`, `State` and `Fault` types. The
[executable interface](Defs.lean) imports only the original definitions.

## One open transition

`Rules A N P` gives the dictionary and the flag test. `Config A N P W`
pairs a Forth state with a world. `dispatch rules c` either takes a local
step or returns `.request p rest`. The request contains unexecuted code
after the primitive, the caller's return stack and the **incoming** store.
The primitive receives just its index and `rest.store`. The top of the data
stack is the list head.

| Reply | Effect of `resume rest reply` |
| --- | --- |
| `.ok st` | Continue with the stack and world in `st`. |
| `.error e st` | Stop with fault `e` and the stack and world in `st`. |

A primitive may update its store even on failure. Local faults such as
missing names and a branch on an empty stack retain the incoming store.
A nonempty branch consumes the flag and enters a one-call block. If the
selected name is missing, the fault occurs **after** the flag was consumed.
Calls and branches save code only. All intervening world changes survive
return. Neither handler replies nor returns can mutate the dictionary.

`Result` is a sum with terminal reply on the left and continuing
configuration on the right, following [Elgot iteration](../../../Semantics/Elgot/Defs.lean).
An event interpreter can issue a request with response type `Reply A W`
and continuation `resume rest`. The runtime requires neither an
[interaction tree](../../../Semantics/ITree/Defs.lean) nor an iteration operator.

## Execution and observations

`stepM` and `runM` accept any `Monad m` with `m : Type → Type v`.
A local transition, a handled request, a return or a final halt each cost
one unit. Zero fuel suspends without invoking the handler. A right result
from `runM` is resumable. The budget does not bound time spent inside
a handler. A monadic refusal, such as outer `none` in `Option`, produces
no machine result. A Forth fault is a terminal machine result.

The [independent rules](Spec.lean) use an arbitrary relation between
primitive inputs and replies. `Runs` counts transitions exactly. `Within`
allows an early terminal result or a live prefix of exactly the specified
length. `Exec` witnesses finite termination. `Stuck` means no next
transition exists. `Diverges` requires one infinite path. Nondeterministic
machines can both diverge and terminate from the same input.

The [public theorems](Thms.lean) give the following comparisons.

* `step_dispatch_iff` interprets open requests against the relation.
  `stuck_iff` characterizes precisely the requests with no possible reply.
* `runM_iff` equates the possible interpreter results with `Within` when
  the [support model](Models.lean) observes singleton returns and relational
  composition for bind. This compares possible results and records
  persistent effects in the explicit world. It does not compare probabilities,
  multiplicities, or hidden changes of external state. `runM_add` is an
  equality of computations under the monad laws, independent of support.
* For total deterministic handlers, `run_iff`, `Runs.terminal_unique`
  and `diverges_iff` identify finite observations, the unique terminal
  cost and the meaning of suspension at every budget.
* `Rules.ofMachine` and `pureHandler` lift any original machine.
  `step_ofMachine` and `run_ofMachine` preserve the world and give
  equality after projection at every budget. `eval_ofMachine` relates
  finite derivations to the original `Eval`. `diverges_ofMachine`
  characterizes exhaustion of the original runner at every budget.
  The original fault observation discards the store.

## Structural induction on successful runs

Import [`Effects.Success.Thms`](Success/Thms.lean) for
`succeeds_iff_derives`. A `Succeeds rules rel n code s t` proof starts
with no saved frames and reaches a normal halt in exactly `n` transitions.
The equivalent [`Derives`](Success/Defs.lean) proof supports induction on
the executed words, including the bodies of recursive calls. The equivalence
holds for arbitrary dictionaries and primitive relations. It describes one
successful path and makes no claim about other paths from the same input.

| Decomposition | Standalone subruns | Total cost |
| --- | --- | --- |
| `succeeds_nil_iff` | None, store unchanged | `1` |
| `succeeds_lit_iff`, `succeeds_prim_iff` | Tail of cost `i` | `i + 1` |
| `succeeds_call_iff` | Body and tail | `1 + i + j` |
| `succeeds_branch_iff` | Selected one-call block and tail | `1 + i + j` |
| `succeeds_branch_body_iff` | Selected dictionary body and tail | `3 + i + j` |
| `succeeds_append_iff` | First and second block | `n + 1 = i + j` |

Two successive subruns share an intermediate store, including the world.
A body's standalone halt counts as a return when it is called. Concatenation
omits the first halt entirely. Both subruns of a call or branch are strictly
shorter. For concatenation, each subrun is strictly shorter when the **other**
block is nonempty. Use `Succeeds.pos` and `Succeeds.one_lt` for the lower
bounds on cost. The [examples](Success/Examples.lean) show how to obtain
strict bounds and test the nested-call costs against the bounded interpreter.

## Check

From the repository root with the pinned Lean toolchain, run

```sh
base=Silmaril.Calculi.Forth.Effects
make check CHECK_TARGETS="+$base.Thms +$base.Examples +$base.Success.Thms +$base.Success.Examples"
lake env leanchecker --fresh "$base.Success.Thms"
```

[Examples](Examples.lean) exercise counter effects across calls, mutation on
failure, refusal, finite branching, a larger computation universe, and the
[integer dialect](../Concrete/Defs.lean) including recursive factorial.
