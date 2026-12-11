# Supplying proofs for curried Lem clauses

[HigherOrder.Mutual.Clauses][install] accepts an ordered recursive group
when the client supplies its signature, pattern coverage and simultaneous
solution. It has no distinguished decreasing argument. Use the
[list adapter](lem-curried-clauses.md) for automatic descent on a list tail.

## Boolean clauses

The [parsed probe][probe] has two members and four right-hand sides.

```ocaml
val f : bool -> bool -> bool
val g : bool -> bool -> bool
let rec f false b = false
and f true b = g false b
and g false b = b
and g true b = f false b
```

[Probe.original][file] proves the values of the two named exports on both
target selections. For every `a` and `b`, `f a b = a && b` and
`g a b = !a && b`. [Probe.unfold_step][laws] checks all four open
equations with **arbitrary** candidate peers. Two unfoldings give the same
table from any starting table. Separately, `Probe.agreement` relates that
step to a demand group and `Probe.bounded` proves its evaluator returns
the specified function of `b` at depth two.

The interleaved variant tests the second argument of `g` and includes
overlapping wildcards. On `f false true` and `g true false`, selecting
the later row would reverse the answer. Replacing the original base row
for `g` by `g false b = f true b` leaves the patterns exhaustive.
Two different total models solve the resulting equations.
`Probe.no_implementation` rules out deterministic publication of this
matrix. [A second file][tests] imports `Clauses.f` and recurses on a
Boolean after a rigid polymorphic argument. Removing the base case or
adding an ill-typed shadowed clause causes the strict reader to decline.

## Polymorphic list clauses

The [list example][peers] applies the ordered rule to the same four
operands as the [automatic list adapter](lem-curried-clauses.md).

```ocaml
val f : forall 'a. list 'a -> bool -> bool
val g : forall 'a. list 'a -> bool -> bool
let rec f [] b = b
and f (x :: xs) b = g xs b
and g [] b = false
and g (x :: xs) b = f xs b
```

[`Peers.agreement`][peer-laws] evaluates both compiled decisions on
arbitrary peer functions, head, tail and Boolean. Each cons row calls
the opposite member on the tail. The [demand group][peers] returns
the entire function of `b`. The checker proves that every call in
this group strictly decreases list length. The [negative test][tests]
changes just the callee in the first cons row. Descent still passes,
but agreement fails.

- [`Peers.equations_iff`][peer-laws] identifies the first-match source
  equations with the four displayed equalities. `Peers.portable`
  characterizes all three target interpretations by those equalities
  at the two transported symbols, assuming the predecessor is preserved.
- [`Peers.reconstructed`, `named` and `bounded`][peer-file] cover the
  original file on both selections. The ordered installation exports
  both functions for every pointed element type. At depth
  `xs.length + 1` the evaluator returns the exported function on `xs`.
- [`Peers.Automatic.same`][automatic] proves equality of both named
  exports with those obtained by linking the same input through
  `Spine.Mutual.adapter`. The proof uses uniqueness of the four equations.

## Supply a declaration

1. Fix a target and pattern profile in `rules`. In the actual layout job,
   construct a [Header][defs] for the original binding list. It checks
   the name order, canonical slots, freshness, pending signatures, and
   one positive arity per member. [Arguments][args] splits each arrow at
   the written arity. Each operand and residual result has its own type.
   [Exports][exports] checks the public parameter names and their embeddings
   into the simultaneous rigid scope.
2. Build one `Matrix` for the preceding model. Each member gets a stable
   subsequence of the original positions. The pattern resolver checks
   linearity and tuple arities on the packed formals. Result annotations
   stay inside the binders. Every child tree sees its own pattern locals,
   then all peers, with globals resolved in the preceding namespace.
   Supply `arms.Exhaustive` over all assignments and inputs.
   [`member?`][reader] can discharge coverage using the existing sufficient
   test and read mixed expressions. `ordinary?` assembles ordinary trees
   for the whole group. Failure of the test leaves proof by hand open.
3. [`Matrix.solution`][equations] takes a public model, proof of the
   first-match equations and uniqueness among public models. Alternatively
   construct a [family solution][family] from local solutions, showing
   that one public model realizes them. An argument rank or a finite
   demand bound can help prove this. Instance-wise uniqueness alone
   does not guarantee coherent exports.
4. Supply an `Implementation` for the designated runtime and the generic
   interpretations. `install` requires a component of the active policy,
   the original declaration and target selection. Its declaration step
   submits **every** annotated premise in file order. The [Whole
   reading][whole] uses the original body subtree of each such premise.
   [Probe.reconstructed][file] proves alignment for the complete files.

## Using a structural certificate

For a candidate table `f` and output `out`, [`Matrix.Unfolds`][defs]
interprets the least matching original RHS with peers from `f`, and
compares its answer with `out` on all written arguments.
[`unfolds_iff`][equations] proves this is precisely one compiled step.
Setting `out = f` recovers the simultaneous equations.

For a typed demand group `g`, [`Matrix.agreement_iff`][structural]
allows either a first-match proof with output `g.step M f` for every
`f`, or a proof about the compiled decisions with arbitrary peers.
At an assignment where these steps agree and `g.structural = true`,
`structuralInstance` uses the existing [rank bound][bound].
`Matrix.equations_structural` proves that the ordered equations
hold exactly at the executable table `g.evalStructural`.
`ofStructural` assembles the public model when each member exports
the full shared parameter scope and agreement holds at every assignment.
[Family][family] specifies the additional coherence needed for smaller
scopes. `Matrix.portable_structural` characterizes the target models
by their tables even for those scopes.

The depth bound concerns the supplied demand semantics. Extensional
step agreement alone gives no bound on an arbitrary evaluation strategy
or on native execution.

## What transfers

`Matrix.hit` gives the result of the least matching pattern for any
candidate table. `Matrix.equations_iff` identifies the relational source
equations with a fixed point of the emitted bodies. The proof uses
[the existing ordered compiler][patterns], standard data and list operations,
and licensed, realized local rules for any extra expression forms.
`Matrix.targets_iff` and `portable` characterize common HOL,
Isabelle/HOL and HOL4 interpretations even without existence or
uniqueness. Transport requires the reduct on the old symbols to be
the preceding model. Named HOL4 realization assumes separated type
operations and injective symbol names.

`source_iff` identifies the unique runtime assignment. `named` and
`later` preserve the canonical lookups and target equations under later
extensions. At other carriers `installed_generic` proves the compiled
equations. `generic_source_iff` requires a justified matrix at those
carriers emitting the same bodies.

This is an opt-in proof rule for ordinary rank-one public schemes.
Recursive names have fixed local monotypes. For class dictionaries,
symbolic lengths or explicitly licensed partial parameter patterns, see
[ordered clauses in the family rule](lem-recursion.md#ordered-clauses-with-symbolic-lengths-or-class-predicates).
Both rules require supplied proofs. The ordinary signatures use Core types
and the existing pattern and expression judgments. The rule does not
establish principal typing or equivalence to the upstream typechecker.
Uniqueness of total equations alone gives no operational termination proof.

## Reproduce

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Tests
PYTHONPATH=tests/lem python3 -B -m recursion.supplied
```

The [replay][replay] builds [pinned Lem][pin] in a temporary directory.
An optional final argument identifies a local Lem repository. It uses the
same input bytes as the Lean regressions. It checks each printed signature
by name and each equation in source order, promoting missing-pattern
warnings to errors. Isabelle lists `g` first in the list example's
function header and preserves the order of the four rows.
The Boolean probe warns about unused `b`. The list probe warns about
unused `x` and `b`. Both selections print the cyclic example too.
HOL4 emits a termination placeholder using `cheat`. Isabelle emits
`lexicographic_order`. Neither native prover runs in this replay.
The Lean proofs use neither script.

[install]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Install.lean
[defs]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Defs.lean
[reader]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Read.lean
[equations]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Thms.lean
[whole]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Written.lean
[args]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Arguments.lean
[exports]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Defs.lean
[family]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Thms.lean
[patterns]: ../../../Silmaril/Logic/Lem/Pattern/Source/Parameters.lean
[probe]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Probe/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Probe/Thms.lean
[file]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Probe/File.lean
[tests]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Tests.lean
[replay]: ../../../tests/lem/recursion/supplied.py
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[structural]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Structural.lean
[bound]: ../../../Silmaril/Logic/Lem/Recursion/Structural/Thms.lean
[peers]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Peers/Defs.lean
[peer-laws]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Peers/Thms.lean
[peer-file]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Peers/File.lean
[automatic]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Peers/Automatic.lean
