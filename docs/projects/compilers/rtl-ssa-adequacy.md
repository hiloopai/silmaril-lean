# When λRTL normalization preserves meaning

## Named cyclic control flow

Fix register and label types `V` and `K` with decidable equality, a value
carrier `α` and a lawful complete Elgot monad `M`. Vary the alphabet of
primitive operations along arbitrary functions. The
[cyclic institution](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Institution/Thms.lean)
compares the native transfer machines on named graphs. With infinitely many
register names, the following square commutes.

```text
mutable transfer classes ─── versionClass ───▶ lexical transfer classes
          │                                              │
        rtlIso                                         ssaIso
          │                                              │
          ▼                                              ▼
mutable block meanings ───── normalize ──────▶ lexical block meanings
```

Each corner is an institution. Each arrow is an isomorphism of its functor
from the common signature category to rooms. Sentences compare **two**
programs. The model category at an alphabet is discrete. The isomorphisms
act identically on models and preserve and reflect satisfaction.
[`blockSquare` and `equationSquare`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Institution/Thms.lean)
give equality of the composite natural isomorphisms.

* Above, programs are quotiented by equality of the entire observable
  computation in every pair-lawful model and every common input. The
  normalization is the repository's `Comparison.version`, whose graph
  is `Versioning.compile`. Its inverse uses `Comparison.deversion`.
* Below, a program meaning is a function of the model and input, with a
  witness that it is realizable in that language. Satisfaction evaluates
  the two functions in the given model at every input. Alphabet change
  precomposes with model reduct. `normalize_of` and `restore_of` identify
  the maps with compilation and deversion on representatives.
* The comparison predicate can be equality, a refinement order, or any
  relation on observable computations. Changing it leaves the exact
  program quotient unchanged. The inverse laws hold on classes and
  realizable meanings. They make no claim of syntactic invertibility.

### Why the two semantics agree

The machine executes the entry, then resolves pending transfers by first
match in the full table. A missing label exits. The
[denotations](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Defs.lean)
solve simultaneous equations indexed by body and environment. Each right
hand side interprets the straight-line region and then routes the result.
No equation calls a transfer machine or a compiler. Cycles can go backward
or revisit a label arbitrarily often.

The [adequacy proof](../../../Silmaril/Proofs/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Blocks.lean)
moves the iteration boundary across a body evaluation using fixpoint,
pure uniformity and codiagonal. Thus both interpretations use the same
choice of recursive solution in `M`. Elgot equations alone supply neither
an order of approximation nor a finite-path characterization.

### What is observed

* Mutable jumps update the block parameter in the outgoing register file.
  `denoteRTL_eq_run` retains the full store. Lexical jumps update the
  parameter in the original environment. `denoteSSA_eq_run` works on any
  graph, even one outside the normalization interface.
* Across languages the result is `M (K × α)`. Any state, alternatives
  or logs represented by `M` remain observable. The mutable register
  file is projected away. `denote_version` reads source register `x`
  from lexical input `(x, 0)`. All other input versions are arbitrary.
  Packet unpacking must undo pairing without additional effects.
* The inverse accepts [lexical graphs](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Comparison/Defs.lean)
  with an SSA entry over version-zero inputs and SSA blocks scoped over
  their single packet parameter. Infinite names supply fresh registers
  for deversion. Forward preservation needs no infinitude assumption.
* `no_store_recovery` proves that even at one model and input, no
  function of the public RTL class recovers the full mutable result.
  A dead write changes register zero without changing any public outcome.
  To observe selected registers, use `LiveOut.attach` **before** versioning.
  [`denote_liveOut`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Thms.lean)
  returns their packed values together with the original exit payload.

### Reproduction

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Thms
```

The [examples](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Examples/Thms.lean)
prove that a loop starting at `n` exits with accumulator `n + 1` after
normalization. The executable `Examples.test 3 5` returns label 1,
payload 4 and countdown 0. Budget 4 stops before the exit lookup.

## Relational semantics of recursion

For powerset nondeterminism there is also a square with **finite primitive
deductions** above and **least solutions in a complete lattice** below.
[`Paths.powersetSquare`, `partSquare` and `square`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Institution/Thms.lean)
are equalities of natural isomorphisms. Each vertical map interprets
the same graph. Each horizontal map uses versioning and deversioning
on realizations. `nativeSquare` connects the transfer-machine quotients
to the least-solution institutions. The same scope, observation and
signature conventions as above apply.

```text
RTL primitive paths ────── version ──────▶ SSA primitive paths
         │                                          │
   rtlAdequate                                 ssaAdequate
         │                                          │
         ▼                                          ▼
RTL least solution ─────── version ──────▶ SSA least solution
```

### Two independent constructions

1. A [cursor](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/SmallStep/Defs.lean)
   carries the remaining syntax and current environment. A transition
   requests at most one primitive reply. Pair unpacking and sum selection
   have their own cursors. A branch resolves its label immediately. In
   the [powerset rules](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Powerset/Defs.lean),
   `Move` checks membership in the request's primitive relation and
   computes a pure successor. `Runs` has just stop and continue rules.
   The rules share pure values, primitive dispatch and table routing
   with the rest of the language. They never call a program evaluator,
   compiler, iteration operator or fixed point.
2. The [least solutions](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Defs.lean)
   use the block equations. For a block call, one unfolding takes the
   union of direct exits and the solutions at internal successors.
   For logged effects it prepends the edge log to the remaining log.
   The denotation takes the least fixed point in the complete lattice of
   outcome sets indexed by configurations. This construction never
   consults the finite path relation.

Grouping requests by block uses [codiagonal and uniformity](../../../Silmaril/Proofs/SSA/LambdaRTL/CFG/Cyclic/Adequacy/SmallStep.lean).
The [powerset theorems](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Powerset/Thms.lean)
give both directions of adequacy and normalization. In particular,
`normalized_iff` characterizes membership in the RTL least solution
by a primitive run of the generated lexical graph. `normalized_sat`
says that a model satisfies the equation of two normalized least
solutions exactly when the two mutable sources have the same finite
primitive returns at every common input. Neither result needs infinite
register names.

### Effect models and limits

The [finite-trace interpretations](../../../Silmaril/Semantics/NondeterministicTrace/Interpretation/Thms.lean)
cover `SetM`, `Part` and nondeterministic ordered monoidal logs.
They lift through `StateT`, `ExceptT` and faithful iteration-preserving
embeddings. `TraceView` requires a faithful observation and a law
relating the chosen iteration to iteration of the exposed local
transitions. The concrete interpretations prove that law.
[`normalized_mem_iff`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Thms.lean)
compares each outcome, initial external state and log. `StateT`
threads external state through steps and exposes final state on return.
Transformer order determines whether state is available on exception.
The log monoid need not commute.

These are **may** observations. The set of finite outcomes can be
infinite. With `Part` it is empty or a singleton. Nontermination and a
blocked primitive both yield no result. An explicit error is observable
in `ExceptT`. No path length, infinite trace, fairness or must-termination
claim follows from the square. For option primitives,
`rtlLeast_iff_runFuel` relates a full result to success with *some*
finite fuel. Failure at one budget cannot establish nontermination.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Examples.Thms
```

The [relational examples](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Finite/Examples/Thms.lean)
include one fixed model and input where the normalized graph returns
exactly `(true, n)` for every natural number `n`. Each increment
overwrites register zero and takes a back edge. A separate deterministic
loop has exactly one finite return after normalization for every input.

## Relation to other presentations

[`blockSquare_coIns` and `Paths.square_coIns`](../../../Silmaril/SSA/LambdaRTL/CFG/Cyclic/Adequacy/Institution/Comorphisms/Thms.lean)
give the two diagrams in `CoIns`, the category of institutions and
comorphisms. The common-signature construction is shared with
[named acyclic and structured recursive regions](rtl-ssa-version-equivalence.md).
That development uses `Version.versionTop` and a self-recursive handler
extension. It also treats the judgement quotient of the acyclic
`versionCoHom`. A forward CFG searches a suffix of its table. A cyclic
CFG searches the entire table, so a back edge can change the meaning.

The second presentation, [Isotope λSSA](lambdassa-theorem-crosswalk.md),
uses positional variables and labels, typed regions and recursive control.
A named packet, a positional block interface and an abstract categorical
model have different input and output types. The
[named-to-flat bridge](../../../Silmaril/SSA/Isotope/Bridge/NamedFlat/WholeRun/Thms.lean)
compares numbered exits of successfully elaborated graphs on agreeing
captured inputs. The cyclic square by itself does not give an isomorphism
onto all positional syntax, its rewrite quotient, or all Freyd models.
Likewise the [Forsp simulation](forsp-control.md) implements a stateful
source machine. It plays no role in these normalization proofs.

```sh
lake build --wfail +Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Institution.Comorphisms.Thms
```
