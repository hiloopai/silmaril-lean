# Algebraic simulation of SSA regions

Use this library to compare two CFGs under the **same instruction
interpretation**. A target may use different labels, packet types,
boundaries and numbers of blocks. For each admitted input, both CFGs
must have the same visible event prefixes and the same first-exit
observations. Both terminate or both diverge.

Import [AlgebraicSimulation.Thms](../../Silmaril/SSA/AlgebraicSimulation/Thms.lean)
and open `Silmaril.SSA.AlgebraicSimulation`. For checked clients, see
[AlgebraicExamples.Defs](../../Silmaril/SSA/AlgebraicExamples/Defs.lean)
and [AlgebraicExamples.Thms](../../Silmaril/SSA/AlgebraicExamples/Thms.lean).

## Choose the algebra and observations

1. In the [instruction language](../../Silmaril/SSA/AlgebraicSimulation/Language.lean),
   index each symbol by a list of Lean types and a result type. For
   inputs `[A, B]`, `Args` is `A × B × Unit`. A `Term` is built from
   fixed total functions, pairs and pure applications.
2. Declare the pure `Equation`s in `Signature.laws`. Each has two
   terms of the same type and a predicate on their common input.
   Supply a `Model` with total pure functions, ordered functions and
   proofs of every declared equation on its guard. Ordered calls
   read and update a world and emit a list of events. `Code.effect`
   threads the world and appends events even if the result is unused.
3. Give each [CFG](../../Silmaril/SSA/AlgebraicSimulation/Defs.lean) its
   own live labels and family of argument packets. `enter` builds the
   initial jump. A body returns either another typed jump or a raw
   boundary value. `observe` projects the boundary and final world
   to the common result type. Include any relevant exit tag and world
   components there. Ordered traces are always visible.
4. Form a `Sentence` with the two CFGs and an input/world guard.
   The input can carry different arguments for the two entries.
   `Holds M s` quantifies over every admitted input and world.
   An empty guard makes the claim vacuous. Supply a witness when
   nonvacuity matters.

`Observation.exit` includes the projected return and the exact trace.
`Observation.events` tests a finite prefix, even on an infinite run.
Step counts and the grouping of events into blocks are invisible.
The [SSA driver](control-flow.md) stores the trace in its packet,
so its separate edge alphabet is empty. `Machine.run_iff` relates
fuelled execution to `advance`. The latter keeps an exit fixed so
that observations persist at larger budgets.

## Lift local matches

| Evidence available | Public theorem |
| --- | --- |
| Declared guarded equation or equality of pure results on admitted inputs | `Holds.of_law`, `Holds.of_pointwise` |
| Equal pure results before a shared continuation, then equal block interpretations | `Code.compute_congr`, `Holds.of_block_eq` |
| A common exit at two possibly different budgets | `Simulates.of_exit` |
| Local cutpoint obligations and a related entry | `Certificate.of_parts`, `Holds.of_certificate` |
| Two comparisons sharing their middle CFG and model | `Holds.trans` on the intersection of guards |

For a `Certificate`, choose a relation on the live packets and a
natural-number rank on the source. At each related pair with a common
history, match one source step by a finite number of target steps.
Both successors must be live and related with identical histories,
or both must exit with the same observation. A zero match therefore
requires a silent live source step and a strictly smaller rank.
Use a common rank when gluing parts, including at back edges.

`Certificate.align_source` matches each source budget.
`Certificate.align_target` reaches a matched target position at or
beyond any requested budget. Its proof decreases the pair of remaining
budget and rank in lexicographic order. Since observations persist,
`Certificate.lift` gives preservation **and reflection**.
`Holds.firstExit`, `Holds.finishes` and `Holds.diverges` express the
consequences for the existing SSA driver. Every live packet can step.
The silent loop client shows why unrestricted zero matches would fail.

## Change signatures

[Translation](../../Silmaril/SSA/AlgebraicSimulation/Translation.lean)
maps typed symbols separately in each class and requires membership
of each translated equation in the target laws. Extra names and laws
are allowed. `reduct f M` interprets source symbols by their images.
The evaluation lemmas cover both the world and the ordered trace.
The [institution](../../Silmaril/SSA/AlgebraicSimulation/Institution.lean)
packages the signature category, sentence translation and discrete
categories of models. Its satisfaction condition is

```lean
Holds M (s.map f) ↔ Holds (reduct f M) s
```

The input, world, event and projected result types stay fixed.
The client embeds arithmetic into a signature with two copies of
each pure name and transfers the law to the first copy.

## Examples and limits

- `Diamond.valid` compares a branch, two arms and a typed join
  with one block that evaluates both arms before selecting the join
  argument. The arms and join are arbitrary pure terms. No equation
  about them is needed. The rank falls from 2 to 1 to 0.
- `divide_valid` uses the explicit equation for self-division on
  positive naturals. `guard_needed` refutes dropping the guard at
  zero in the model using Lean natural-number division.
- `order_matters` refutes exchanging two writes. The world and
  result are unchanged, but the event lists differ.

Blocks are deterministic and total. Loops may diverge. There is no
implicit semantics for faults, nondeterminism, undefined behavior,
concurrency or instruction costs. The library supplies sufficient
proof rules. It does not select regions, infer equations, discover
relations or establish adequacy for a particular compiler.
For concurrent observations including joint deadlock, see the separate
[fork exchange](ssa-v2/comparisons/thread-order.md),
[join and detach exchange](ssa-v2/comparisons/handle-order.md) and
[framing and name-forgetting rules](ssa-v2/comparisons/structural-order.md)
for Neel Krishnaswami’s SSA.

## Check

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AlgebraicSimulation.Thms +Silmaril.SSA.AlgebraicExamples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/SSA/AlgebraicExamples/Thms.lean
lake env leanchecker --fresh Silmaril.SSA.AlgebraicExamples.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 AlgebraicExamples AlgebraicSimulation
```

The [audit](../../tests/ssa/krishnaswami/ClosureAudit.lean) visits
both topics and their proof modules. The zero counts nested historical
source topics. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Lift a checked bitvector rewrite

Import [PureEqSimulation.Thms](../../Silmaril/SSA/PureEqSimulation/Thms.lean)
and open `Silmaril.SSA.PureEqSimulation`. This optional client uses the
[PureEq checker](pure-equality.md) and the simulation API above.
Neither library imports the client.

1. Supply the ordered slot tables, premise equations `ps`, exact output
   pair `goal` and a certificate `c`. Prove `PureEq.check ps goal c = true`
   by kernel reduction. The [client definitions](../../Silmaril/SSA/PureEqSimulation/Defs.lean)
   include a small hand-written certificate. The
   [external egg request client](egg-requests.md) replays a generated
   certificate through the same graph theorem.
2. Choose a lawful model `M` of `signature s`. The only instruction
   equations fix modular addition and bitwise XOR. Named unary and
   binary functions are arbitrary. `model m` supplies one such
   interpretation from a `PureEq.Model`. `atInput M x` reads the
   same functions at the current input slots `x`. `atInput_model`
   recovers `m` when given its original inputs.
3. Prove that the guard implies `PureEq.Satisfies (atInput M x) ps`.
   `eval_translate` identifies the two evaluations of each expression
   tree. `checked_eq` uses `PureEq.check_sound` at exactly that model
   and valuation. `checked_return` lifts the result to a comparison
   of pure return blocks.
4. For a diamond, pass the other arm, a shared pure join and the
   entry guard to `checked_diamond`. The premise obligation applies
   only at `(true, x)`. The proof composes `Diamond.valid` with a
   common one-step exit of the two eager blocks.

In `Example.valid`, the right arm changes from `blend a (scale b)`
to `blend b (scale a)` when `a = b`. The left arm returns `a XOR b`
for arbitrary inputs. The client rejects missing premises and reversed
endpoints. Removing the guard gives different right-arm outputs,
15 and 13, for inputs 3 and 5 in the concrete 8-bit interpretation.

The adapter has one bitvector width and no ordered symbols. It preserves
the result and world with an empty trace. Replay checks a pure equation.
The structural simulation is a separate Lean proof. No e-graph, proof
search or producer executable runs during this check. The PureEq
[checker limits](../../Silmaril/SSA/PureEq/Defs.lean) still apply.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.PureEqSimulation.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/SSA/PureEqSimulation/Thms.lean
lake env leanchecker --fresh Silmaril.SSA.PureEqSimulation.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 PureEqSimulation
```

## Sources

[Neel Krishnaswami](../../NOTICES/KrishnaswamiSSA/README.md) authored
the SSA development. See Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
This library builds on Silmaril's typed jumps and driver. The simulation
rules and examples here are original. The
[classic institution](../../Silmaril/Logic/Institution/Basic.lean)
follows Goguen and Burstall, [*Institutions*](https://doi.org/10.1145/147508.147524),
Definition 1.
