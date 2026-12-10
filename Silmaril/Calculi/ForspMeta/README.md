# Forsp in Forsp

Two fixed programs run on the [Forsp machine](../Forsp/README.md).
[Program.lean](Program.lean) interprets the full machine using typed data
primitives. It has a proof of soundness and completeness.
[Text.lean](Text.lean) is an independent Forsp source program using the
unmodified reference handler. It has executable tests.

## Try both

From the repository root, build the proofs and run the [checks](Checks.lean).

```sh
lake build --wfail +Silmaril.Calculi.ForspMeta.Thms +Silmaril.Calculi.ForspMeta.Checks
lake env leanchecker --fresh Silmaril.Calculi.ForspMeta.Thms
```

Both evaluations below produce the single output `120`. The first budget
counts guest transitions. The second counts host transitions.

```sh
lake env lean --stdin <<'LEAN'
import Silmaril.Calculi.ForspMeta.Examples
import Silmaril.Calculi.ForspMeta.Text
open Silmaril.Calculi.ForspMeta
#eval match Demo.reference 700 Demo.factorial with
  | .ok (some (.done st)) => some st.world.output
  | _ => none
#eval match Text.run 500000 Demo.factorial with
  | .ok (.done st) => some st.world.output
  | _ => none
LEAN
```

Replace `Demo.factorial` with a string such as `"(6 7 * print)"`.
The [reader](../ForspSyntax/Eval.lean) takes one computation followed by
optional input objects for `read`. To export a standalone Forsp file,
replace the two evaluations with
`#eval IO.println (Text.source ++ "\n" ++ Demo.factorial)`.

## Guest variants

The same [interpreter](Program.lean) runs all three [examples](Examples.lean).

| Guest | Primitive set | Observable behavior |
| --- | --- | --- |
| `Demo.reference` | 17 reference primitives, including I/O and arithmetic | `(6 7 *)` leaves 42 |
| `Demo.bindingsOnly` | `push` and `pop` only | The same guest faults on `*`, retaining 7 and 6 |
| `Demo.Requests` | Dynamic computation, explicit force, binding and failure | Quote is named `lit`. Local rebinding survives only inside the generated call. The final fault retains both counter updates. |

The first two both run `(1 $x (x 3 $x x) $f 2 $x f x)`, leaving
`[2, 3, 1]` top first. The thunk sees its captured 1, binds 3 locally,
then returns to the caller's 2.

## Partial and nondeterministic primitives

[Choice](Choice.lean) runs `(ask)`. After name resolution the primitive
can continue with world 1 or fault with world 2. Disabling it allows no
reply. Run this after the build above to see the results and their worlds.

```sh
lake env lean --stdin <<'LEAN'
import Silmaril.Calculi.ForspMeta.Choice
open Silmaril.Calculi.ForspMeta
def report (enabled : Bool) (n : Nat) :=
  (interpretAll Choice.lang (Choice.replies enabled) n Choice.program).map fun
    | .more c => ("suspended", c.store.world)
    | .done s => ("done", s.world)
    | .error _ s => ("fault", s.world)
#eval report true 2
#eval report true 3
#eval report false 1
#eval report false 2
LEAN
```

| Enabled | Guest budget | Outcomes |
| --- | ---: | --- |
| Yes | 2 | Suspended at the return (1), fault (2) |
| Yes | 3 | Done (1), fault (2) |
| No | 1 | Suspended before the invocation (0) |
| No | 2 | Empty set |

`Choice.outcomes` characterizes all host outcomes from budget 2 onward.
At each invocation [liftPrim](Spec.lean) relates the request to one
allowed reply. Choices can change on repeated requests with the same
store. A blocked request has no successor. This is distinct from an
explicit guest fault, which has a transition and an observable store.

For finite lists of replies, [interpretAll](Enumerate.lean) traverses
the core's host request tree. `mem_interpretAll` equates list membership
with guest reachability. Paths can yield duplicate answers and the
number of paths can grow exponentially. The general theorem needs
neither enumeration nor decidability of the primitive relation.

## What executes

`start n c` prepends two input instructions to `interpreter`. They quote
a live guest configuration and push a number. By `load_interpreter` the
remaining code and bindings are identical for every program and budget.
Pass a guest `Config.start` for a new computation or a suspended configuration
to resume. Guest objects, including labelled pairs and closures, remain
intact inside host literals.

`Block.object` expands the fixed interpreter into Forsp syntax.
A branch expands to `(yes) (no) select $fn fn`. The selected thunk
captures the environment before the temporary binding. A live transition
calls another copy of the loop thunk with a smaller budget.

The [host handler](Defs.lean) implements stack operations, tag tests,
field access, constructors, dictionary lookup, allocation and one guest
primitive request. `invoke` returns an action and the updated store as
data. The Forsp program examines the reply, constructs control and saves
or restores frames. `handler_data_only` rules out a host force or compute
action from any primitive. The runtime imports no proofs.

## Correctness and limits

[Thms.lean](Thms.lean) exposes the following contracts.

- `Realizes` relates an arbitrary bounded guest semantics to the decoded
  successful executions of a Forsp host. `Realizes.comp` composes two
  such relations, including their input maps, fuel bounds and observations.
- `realizes_rel` instantiates the relation with the core's independent
  [Step and Runs rules](../Forsp/Spec.lean) on both sides via `Within`.
  Guest symbols need decidable equality. Literal, primitive and world
  types, allocation rules and the guest primitive relation are arbitrary.
- `host_within_iff` gives the entire host outcome set at any sufficient
  budget. It is exactly the image under `returned` of the guest outcomes.
  Each guest success, fault or suspended configuration is encoded in a
  normal host return. If the guest set is empty, the host set is empty.
- `liftPrim_graph` recovers the ordinary handler exactly on graphs.
  `realizes` and the following results specialize to total deterministic
  handlers.
- `simulation` and `observation` guarantee a normal host return with
  exactly the guest result for any host fuel at least `13 + 134 * (n + 1)`.
  This upper bound counts machine transitions. Primitive work and memory
  use have no such bound. `interpret` uses this budget and always returns
  `some`, even for guest errors and suspensions.
- `step_iff`, `within_iff` and `suspended_iff` cover one transition,
  a bounded run and an exact live prefix. The full store, labels, control
  and frames are preserved where present. `finite_iff` covers finite
  successes and faults. `diverges_iff` requires suspension at every budget.
- `interpret_twice` runs this host as a guest of itself. `factorial_five`
  transfers the core's 607-transition fixed-point example.

The [proofs](../../Proofs/Calculi/ForspMeta/) first certify the expansion
of words and branches using core executions. A finite walk through the
dispatch tree records each request and its reply continuation, stopping
at recursive calls and returns. The core's `step_dispatch_iff` connects
dispatch to `Step`. Induction on the guest budget then identifies the
outcomes of each recursive call. This one proof also supplies the total
handler simulation.

## Reference text demo

`Text.source` reads the guest as data. It shares the operand stack,
searches a separate dictionary, and wraps guest bodies in host closures.
It recognizes the binding and environment primitives by value, so aliases
work. The checks include two levels of interpretation using
`Text.run 20000000 (Text.source ++ "\n(42 print)")`.

The proof above applies to `interpreter`. The text demo is tested on
successful reader programs, comparing scalar stacks and outputs, sharing
tests, and remaining input. Its returned store belongs to the host.
Closure representations, allocation counts, fault details and suspension
points can differ from a direct guest run.

Anthony Bonkoski's [article](https://xorvoid.com/forsp.html) and
[self-evaluator](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/examples/forsp.fp)
motivate the demo. The source here is original. The standalone factorial
example also runs on the [C revision](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
identified by the core's [source hash](../Forsp/README.md#sources).
