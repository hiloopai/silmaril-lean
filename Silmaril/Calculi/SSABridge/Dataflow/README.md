# When do native Let equations reflect λ_lab equality?

**Neel Krishnaswami** wrote *ssa-v2*, including the intrinsic λ_iter
and λ_lab calculi, their equations, the translations C and D and the
source round-trip proofs. See the [notice][notice] for permission,
third-party attribution and revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The paper discussed in
the notes is Jad Ghalayini and Neel Krishnaswami’s
[*The Denotational Semantics of SSA*][paper].

The normalizer, native comparisons and separating models here are
**new Silmaril proofs**. They leave the source and native rules unchanged.

## Result

On the three interfaces below, equality of normal forms decides the
original λ_iter equations, the corresponding λ_lab equations, and the
specified native equations. The decision procedure needs decidable
equality on the two data alphabets. The equivalence theorems need no
such assumption. Native proofs may use intermediate terms outside the
fragment. In particular, the negative results exclude derivations in the
full indicated theories.

Import [`Silmaril.Calculi.SSABridge.Dataflow.Thms`](Thms.lean).
Names below are in `Silmaril.Calculi.SSABridge.Dataflow`.

| [Program](Programs.lean) | Inputs | Computation |
| --- | --- | --- |
| `expr a` | Two base values | Evaluate an open expression. |
| `branch l r` | One state | Call `select` on the state. The sum tag selects an arm. Input 0 is the supplied payload, input 1 the old state. |
| `loop l r` | None | Call `start` once. Run the branch and pass its result to `step`. Return its left payload or feed its right payload back as the next state. |

All results have one base type `A`. The [signature](Defs.lean)
has arbitrary pure symbols `P` of type `A × A → A` and arbitrary
effectful reads `E` of type `A → A`. The distinct effectful controls
are `start : 1 → A` and `select, step : A → A + A`. The bridge
uses exactly these symbols, with pure effect `false`, an empty
free-name context and newest-first bound slots.

A `Plan` can nest requests, ordered pairs fed to a binary primitive,
parallel pairs fed to a binary primitive, and bindings that use the
same result for both arguments. `Plan.normal` turns forks into ordered
pairs and expands pure shares. It **keeps effectful shares**.
`Program.admitted` checks that both operands of every fork are pure.
A sequential computation can use arbitrarily many effects, including
shared results. Normalization is idempotent and always returns an
admitted program. Expanding nested pure shares can increase size exponentially.

## Which relation is tested?

Each row gives an iff with `x.normal = y.normal`, for two programs
in the same context. See [Equations](Equations.lean) and [Labels](Labels.lean).

| Endpoints | Theorem in `Program` | Scope |
| --- | --- | --- |
| `SSA.Eqv` on `source` | `source_iff` | All three interfaces |
| `SSA.LEqv` on C with the returning continuation | `region_iff` | All three |
| `SSA.LEqv` on the label abstracting the newest input | `label_iff` | Open interfaces |
| `SSA.Rgn.Eqv` after forwarding to a fixed lexical exit | `send_iff` | Any exit of type `A` |
| LetCase `LocallyNameless.Equiv` and `AbortEquiv` | `case_iff`, `caseAbort_iff` | Open interfaces |
| LetIter `LocallyNameless.Equiv` and `AbortEquiv` | `iter_iff`, `iterAbort_iff` | All three |
| `LetParIter.Equiv` at `typing`, including native parallel pairs | `par_iff` | Both endpoints admitted |

`normal_of_par` needs no purity guard. `embed_case` identifies
the LetCase inclusion with `toIter`. `par_serial` relates an
admitted derivation to `parDerivation` of its source. For the
sequential inclusion itself, `serial_iff` requires no guard.

## Forward and inverse translations

* `iter_region_iff`, `case_region_iff` and `par_region_iff`
  compare native derivations directly with equality after C.
* `region_image_iff` and `label_image_iff` recognize an equation
  class by comparing D of the independent region or label with the
  source representative. `iterD_iff` reflects native extended equality
  of the **actual D translations** when both have source representatives
  up to `SSA.Eqv`. `D_normal_iff` computes the same test on those
  representatives. `iter_roundtrip` compares D after C in LetIter.
* [Readback](Readback.lean) proves existence and uniqueness of a normal
  program for any native endpoint, region or label equivalent to an
  image representative. Given that representative, normalize it.
  `iter_inverse` compares D directly with the native term.
  `case_inverse` and `par_inverse` recompile a representative of D
  because D may produce syntax outside the smaller grammar or selected
  derivations. These are inverses on equation classes. Membership for
  arbitrary input code is a hypothesis.

## Why the restrictions matter

The [separating interpretation](Model.lean) records the input, primitive,
ordered operands and one nondeterministic bit per read. Two independent
evaluations yield a Cartesian product of outcomes. A binding used twice
admits only the diagonal. An effectful operand has two distinct samples,
so its diagonal cannot be such a product. `Plan.outcomes_iff` recovers
normal forms from these sets. The two control interpretations force
opposite arms and then return. This suffices for separation. Positive
proofs use the equation constructors, so they impose no bound on loop
visits and allow nontermination.

* `Plan.duplicate_iff` and `par_duplicate_iff` characterize exactly
  when sharing can be replaced by independent evaluation.
  [Purity](Purity.lean) tests existence of a pure representative under
  all four theories. The representative may lie outside the grammar.
* [The counter example](Counter.lean) uses the existing lawful
  [snapshot pairing][snapshot]. Both requests increment the same integer
  and return its previous value. Starting at zero, the fork returns
  `0` and sequential pairing returns `1`, both with final counter `2`.
  `Counter.separation` gives identical source syntax and λ_lab equality
  but native inequivalence. `Counter.outside_image` excludes equivalence
  to **every** admitted program in this context. The chosen pairing
  makes no assumption about interleaving or a hardware memory model.

## Source claims and limits

* `notes/ssa.md` §5 item 3 concerns the converse of (E3).
  [Lexical reflection][lexical] already covers the independent lexical
  theory. This extension proves the native Let part of that comparison
  on the stated images. It reuses `lean/SSA/Trans/Equivalence.lean`,
  `DEqv.lean` and `RoundTripLab.lean` through the public
  [translation theorems][translations].
* `notes/lambda-iter-and-eec.md` §7 item 1 asks which maps may be
  used in uniformity. For the open state maps here the test for
  equivalence to a pure map is exact, as is the duplication test
  derived from `lean/SSA/Iter/Eqv.lean` (pure let-β).
  [Uniformity][uniformity] still requires its commuting square.
  This does not classify all maps satisfying individual squares.
* The expressions have a specific sharing binder and the control
  instructions above. General lets, arbitrary nested loops, empty
  elimination, multiple independent exits, native LambdaSSA graphs
  and arbitrary effectful parallel pairing remain outside this
  comparison. See the [earlier separations][earlier] for abort
  sequencing and label tables.

## Reproduce

[Checks.lean](Checks.lean) imports only the public theorem header.
It compares two feedback programs through λ_lab and native LetParIter,
checks D after C, distinguishes the two case arms with empty data
alphabets and rejects an effectful duplication.

```sh
lake build --wfail +Silmaril.Calculi.SSABridge.Dataflow.Checks
lake env leanchecker --fresh Silmaril.Calculi.SSABridge.Dataflow.Checks
make check CHECK_TARGETS=+Silmaril.Calculi.SSABridge.Dataflow.Checks
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[paper]: https://arxiv.org/abs/2411.09347v2
[lexical]: ../../../../docs/projects/compilers/ssa-v2/sequential.md#lexical
[earlier]: ../../../../docs/projects/compilers/ssa-native-equations.md
[translations]: ../../../SSA/Krishnaswami/Trans/Equivalence/Thms.lean
[snapshot]: ../../../SSA/Isotope/LetParIter/While/Examples/Separation/Thms.lean
[uniformity]: ../../../SSA/NativeEquations/Uniformity.lean
