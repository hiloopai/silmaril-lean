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
