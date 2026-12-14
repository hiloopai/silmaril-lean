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

## Check

From the repository root with the pinned Lean toolchain, run

```sh
make check CHECK_TARGETS="+Silmaril.Calculi.Forth.Effects.Thms +Silmaril.Calculi.Forth.Effects.Examples"
lake env leanchecker --fresh Silmaril.Calculi.Forth.Effects.Thms
```

[Examples](Examples.lean) exercise counter effects across calls, mutation on
failure, refusal, finite branching, a larger computation universe, and the
[integer dialect](../Concrete/Defs.lean) including recursive factorial.
