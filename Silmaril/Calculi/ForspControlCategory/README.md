# From SSA control flow to Forsp

The compiler preserves and reflects **finite successful outputs**. A native
Isotope λSSA region returns a label, a payload and a world. The existing
[Forsp compiler](../ForspControl/Defs.lean) represents the first two by
one boxed value and leaves the world in the store. The correspondence covers
every successful final store, even with nested mutually recursive CFGs and
partial, stateful, nondeterministic instructions.

The bridge is in `Silmaril.Calculi.ForspControlCategory`. The
[original compiler guide](../../../docs/projects/compilers/forsp-control.md)
describes the library words, closures and register effects.

## What composes

An interface with `m` ports has observations `Fin m × Value α × W`.
An [SSA program](Ports/Defs.lean) from `m` to `n` is a table of `m`
regions. At entry `i`, the payload is variable zero. Ambient inputs start
at one. `Bounded` says every successful exit fits in `Fin n`. It imposes
no bound on internal jumps or on the number of steps.

Given `a : m → n` and `b : n → l`, the two implementations of composition
are as follows.

- In SSA, `link a b` installs `b` as the local blocks of a CFG. An exit
  `(j, y, t)` of `a` selects entry `j` of `b` with argument `y` and world
  `t`. The handler keeps index zero and skips the old argument, so the
  ambient inputs retain their meanings. It shifts its free labels by `n`
  to prevent a result from jumping back into the local table.
- In Forsp, `(compile a).seq (compile b)` concatenates two balanced
  programs. Each consumes a boxed `inr^i (inl x)`. The router strips the
  right injections, selects one entry and binds the payload. On success it
  leaves a new boxed transfer above the same stack suffix, with the
  library environment restored. The next router can consume that transfer
  directly.

[`link_iff`](Ports/Thms.lean) proves the SSA factorization in both directions.
`Realizes` requires that **all** successful results have this shape and that
their relation is the same for every suffix. Without that requirement,
filtering malformed results out of a prefix could lose a later success.
`Realizes.seq` proves closure for arbitrary Forsp programs satisfying the
contract. `compile_link` compares the successful store sets of the compiled
CFG and the concatenated code on every valid entry and suffix.

## Program categories and institutions

The [categories](Category/Defs.lean) are model-indexed semantic quotients
presented as sets of definable relations. An SSA arrow has a bounded table
as a witness. A Forsp arrow has a balanced program satisfying `Realizes` as
a witness. Composition is relational composition, witnessed by native CFG
linking and by Forsp concatenation respectively. Passing each input to its
matching exit and executing empty code realize the identities.

[`compiler_map`](Category/Thms.lean) identifies the functor on arrows with
compilation on representatives. The functor is faithful and commutes with
both interpretations into `RelCat`. The Forsp relation comes from the
[shared semantic functor](../ForspCategory/Category/Defs.lean) on pairs of
successful boxed stores. Equality here is specific to the calling convention
and the chosen model. We do not identify the corresponding unrestricted
store transformers or claim fullness.

The [institution](Institution/Thms.lean) uses opcode types as signatures
and all functions as signature morphisms. Models are discrete. A native
model supplies a world type, ambient inputs and a transition relation.
Native satisfaction compares sets of successful input/output judgments by
equality or inclusion. A target profile interprets public opcodes inside a
private alphabet and supplies an exact machine specification. It uses the
[shared Forsp institution](../ForspCategory/Institution/Defs.lean) with a
view that passes one untagged argument and observes a tagged return.

- `comorphism` compiles both sides of a sentence and reduces a profile to
  its public instruction interpretation. `Profile.behavior_entry` equates
  the independently defined semantics. `valid_iff` uses a canonical
  profile for every native model.
- `restriction` relates profile models to the shared Forsp institution
  over the [opcode alphabet functor](Alphabet/Defs.lean). Compilation
  [commutes with renaming](Alphabet/Thms.lean) even if opcodes are identified.
- `Profile.atPorts` uses tagged inputs for whole tables. In this view
  `ports_eq` and `ports_le` identify Forsp satisfaction with equality and
  inclusion of the actual SSA arrows.

## Operational and denotational results

| Interface | Result |
| --- | --- |
| [Single terms and regions](Thms.lean) | `term_iff`, `region_iff`, `returns_region`, counted `runs_region_iff`, executable `run_region_iff`, and `prelude_iff` for initialization from primitives |
| [Interaction trees](ITree/Thms.lean) | `itree_region_iff` and `itree_compile_iff` identify all successful returns of the shared unbounded request tree |
| [Monadic expressions](Elgot/Thms.lean) | `Realizes.expression` pops the boxed result in the powerset model. `Realizes.observed_expression` transports this result along an iteration-preserving observation that agrees on primitives |
| [Mutable λRTL](RTL/Thms.lean) | `run_named` and `run_graph` reflect named joins and flat cyclic CFGs. `graph_sat` compares the [least block solutions](../../SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Thms.lean) in the shared Forsp institution |

The [primitive contract](Defs.lean) requires the prescribed replies and
allows extra faults only. `spec_exact` covers arbitrary instruction
relations. `handler_exact` covers executable partial functions, which can
fault on undefined instructions. Forward simulation alone needs only
`Supports`. A spurious successful primitive reply could invalidate reflection.

The [reflection proof](../../Proofs/Calculi/ForspControlCategory/Driver.lean)
uses the [least call relation](../ForspTyped/Partial/Thms.lean).
[Fixed-point induction](../../Proofs/Calculi/ForspControlCategory/Calculus.lean)
bounds recursive calls while allowing library closures to unfold. One layer
of the driver either subtracts the local arity on exit or runs the selected
block and follows the next transfer in the captured environment. The
induction establishes a finite native `Follow` derivation for every
successful driver call. The original forward simulations and machine
adequacy give the two directions at depth zero.

For RTL, the [register-effect translation](../../SSA/LambdaRTL/StatefulSSA/Defs.lean)
uses the entire register file as the world. The result holds for any
`Option` value algebra. First-match lookup, backward jumps and overwrites
are preserved without freshness assumptions. Reflection of graph equations
and refinements requires injective external label numbering. The
[normalized compiler](Normalized/README.md) takes a different route via
the admitted positional λSSA graph. Its world is the primitive state.
It supports nondeterministic operations and typed input records, and
observes the exit and payload without the final register file.

## Limits and checks

Absence of success does not distinguish a fault, a blocked instruction
or an infinite run. No theorem equates the full trees, compares transition
counts or proves contextual equivalence in unrestricted Forsp. There is no
converse here for the simple Boolean expression language, the let calculi
or the separate structured RTL loop compiler. The target is untyped Forsp. Unrestricted
target models and the C interpreter are outside this comparison.

The [examples](Examples/Thms.lean) exercise both branches of a two-port
pipeline, a changed world and a preserved ambient input. They prove a
monadic result on every suffix, exclude a forged return from a back edge,
show strict refinement due solely to nondeterministic world changes and
exhibit the failure of equation reflection when exit numbers collide.

Run from the repository root with the pinned Lean toolchain and dependencies.
The [normalized compiler](Normalized/README.md#checks) has a separate test root.

```sh
lake build --wfail +Silmaril.Calculi.ForspControlCategory.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspControlCategory.Examples.Thms
make check CHECK_TARGETS='+Silmaril.Calculi.ForspControlCategory.Examples.Thms +Silmaril.Calculi.ForspControl.Examples +Silmaril.Calculi.ForspControl.RTL.Examples'
```
