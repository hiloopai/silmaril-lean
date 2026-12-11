# Forsp as an interaction tree

What can the word `ask` do? Its denotation exposes a request with the current
store and a continuation for each possible reply. One specification permits a
normal return in world 1 or a fault in world 2. Another permits no reply, so
the request blocks. A third permits `ask` to force itself again or to
continue. Under that specification the same tree can both diverge and return.

## Try the example

From the repository root, build the [theorems](Thms.lean) and
[examples](Examples.lean) and replay their dependencies in the kernel.

```sh
lake build --wfail +Silmaril.Calculi.ForspITree.Thms +Silmaril.Calculi.ForspITree.Examples
lake env leanchecker --fresh Silmaril.Calculi.ForspITree.Examples
```

Save the following as `/tmp/ForspTree.lean` and run
`lake env lean -DwarningAsError=true /tmp/ForspTree.lean`.
The proofs concern the unbounded tree. The two evaluations run the
[bounded self-interpreter](../ForspMeta/README.md) with three guest steps.
They print `[("done", 1), ("fault", 2)]` and `[]`, respectively.

```lean
module

import Silmaril.Calculi.ForspITree.Examples
meta import Silmaril.Calculi.ForspMeta.Choice

open Silmaril.Calculi
open ForspITree ForspMeta.Choice

-- One unbounded tree, two different primitive specifications.
example : Returns (spec true) (denote lang program) (.ok { program.store with world := 1 }) :=
  (Examples.ask_returns true _).mpr ⟨rfl, .inl rfl⟩

example : Blocked (spec false) (denote lang program) := Examples.ask_blocked

-- The environment and stack can both be stored in arrays.
private abbrev V := Forsp.Obj String Nat Unit
private abbrev arrays : Forsp.Carriers := ⟨String, Nat, Unit, Array (String × V), Array V, Nat⟩

example : denoteStored arrays lang program.load = denote lang program :=
  denoteStored_load arrays lang program

-- Enumerate the bounded self-interpreter's replies to the same guest word.
private def observed (enabled : Bool) :=
  (ForspMeta.interpretAll lang (replies enabled) 3 program).map fun
    | .done st => ("done", st.world)
    | .error _ st => ("fault", st.world)
    | .more c => ("suspended", c.store.world)

#eval observed true
#eval observed false
```

## Construction

[Defs](Defs.lean) maps a [Forsp](../Forsp/README.md) configuration to a
[weak interaction tree](../../Semantics/ITree/Defs.lean).
`body` handles one round. A local transition returns either a terminal
outcome or a configuration to continue with. A primitive call emits
`Event.prim op store`. Its typed reply is an action (`next`, `force`,
`compute` or `fail`) and a new store. The continuation uses the core
`resume` with the saved code and frames.

`denote` uses complete Elgot iteration of `body`. It is noncomputable and
takes neither fuel nor a primitive specification. In this weak model,
`tau t = t`. An infinite sequence of silent steps denotes `ITree.diverge`.
For untyped code, `code rules program` takes a store and returns a tree of
`Outcome`. The entire stack, environment and world are observable even on
failure. A program can leave any number of values on the stack.

`denoteStored` iterates on a bundled `Forsp.Carriers` implementation.
Requests expose the list view and replies load the new store. Under
`LawfulEnv` and `LawfulStack`, `denoteStored_view` gives equality of entire
trees by uniformity of iteration. No inverse law on hidden storage is needed.

## Correspondence with execution

[Observations](Observe.lean) restrict each event independently by an arbitrary
`PrimSpec`. No decidability, totality, finite branching or fixed handler is
required. The [public equivalences](Thms.lean) work in both directions.

| Theorem | What coincides |
| --- | --- |
| `body_iff`, `blocked_body_iff` | One round with `Step`, and an unanswered request with `Stuck` |
| `reaches_iff` | Trees reached by finitely many permitted replies with residual trees of finite `Runs`, including suspensions |
| `returns_iff` | Possible normal and exceptional returns with terminal `Runs` |
| `mayBlock_iff` | A reachable unanswered request with a reachable stuck configuration |
| `mayDiverge_iff` | A path answering requests forever or reaching silent divergence with one infinite operational path |
| `bottom_iff` | Silent divergence with an infinite path under the empty reply relation |
| `code_iff` | Finite returns with the [least fixed point for unrestricted code](../ForspTyped/Partial/Thms.lean) |

The [normalization proof](../../Proofs/Calculi/ForspITree/Normalize.lean)
recovers a finite silent prefix whenever the tree exposes a return or an
event. This is needed for reflection because the iteration equation alone
does not determine the result of a silent loop. The
[divergence proof](../../Proofs/Calculi/ForspITree/Infinite.lean)
constructs a coherent path. Arbitrarily long finite executions alone would
not suffice under infinite branching. Divergence here is existential.

## Composition and self-interpretation

- `returns_bind` turns tree bind into relational composition.
  `code_append` equates finite outcome relations when the prefix ends at a
  quotation boundary. Only success passes the store to the suffix. The
  append theorem here concerns observations and does not assert tree equality.
- `Thms` supplies `Small.{0} (ITree.Tree (Event S D P W) A)` for every
  `A : Type`, so the library's Elgot folds can use this signature.
- In [Examples](Examples.lean), `interpreter_returns_iff` identifies every
  host return with an encoded guest result at the supplied budget, including
  fault and suspension. By varying just the budget, `guest_returns_iff`
  recovers exactly the unbounded guest's finite terminal outcomes. These
  results leave the interpreter unchanged. The host and guest expose
  different events, and the theorems compare decoded returns.
- The same file proves the reference factorial prints 120 and that omega
  has an infinite path. Weak trees hide elapsed silent steps. Use the core
  `Runs` or `Within` relations when exact budgets matter.
