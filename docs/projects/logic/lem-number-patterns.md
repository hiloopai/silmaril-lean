# Guarded numeric patterns in Lem

Import [`Silmaril.Logic.Lem.Pattern.Number.Thms`](../../../Silmaril/Logic/Lem/Pattern/Number/Thms.lean).
The positive pattern `x + k` converts the written numeral to the input type,
tests whether the threshold is at most the input, and binds the input minus
the threshold. The binder has the input type. At zero the pattern binds the
input unchanged. Lem requires [three classes][typing] even at zero.
Their [absolute identities][names] are `Num.Numeral`, `Basic_classes.Ord`
and `Num.NumMinus`. A `NumAdd` dictionary is unnecessary.

## Resolution and meaning

- `resolve_nat` and `resolve_shift` preserve builtin `nat` and supplied
  inverse views, including the unary coverage evidence for `Num.natural`.
  `nat_agrees` proves that the guarded Nat projections yield exactly the
  same binding environments as the existing addition relation, for every
  threshold. The earlier views retain their original interpretation.
- `resolve_number` and `resolve_missing` describe the remaining alternatives.
  `Resolver.number?` defaults to `none`. `extend_keeps`, `extend_declines` and
  `extend_authorized` describe priority and the evidence for a new view.
- [`Prepared.classViews`](../../../Silmaril/Logic/Lem/Standard/Views.lean) uses
  the preceding world's class notes in ordinary, partial and sugar matches.
  [`Support.ofWorld_selected`](../../../Silmaril/Logic/Lem/Pattern/Number/Thms.lean)
  identifies the three typed projections from one ordered inventory,
  including instance prerequisites. A missing method or instance, an
  explicit method replacement, an ambiguous product grouping or exhausted
  search prevents this specialization. It uses closed dictionaries and
  does not abstract over missing instances.
- `Ops.matches_iff` describes the test and the extended environment for
  every type assignment. `Ops.first_hit`, `Ops.first_skip` and
  `Ops.compile_cons` give the winning row, its arbitrary body and the
  fall-through to the remaining rows or fallback. The existing conjunction,
  field and literal patterns implement the guard. Coverage and duplicate
  binder checks remain in force.

The [tests](../../../Silmaril/Logic/Lem/Pattern/Number/Tests.lean) use
asymmetric methods on another carrier and replace the order in an unopened
module. Only a preceding instance changes the installed source function.
Lem can look up dictionaries again during emission. The source equations
alone give no guarantee about a later replacement.

## Signed words and the compiler pin

[`Num.int32`][num] uses modular numeral conversion and subtraction.
Isabelle prints `word_sle`. HOL4's [overload table][overload] assigns
`<=` to signed `word_le` and `<=+` to unsigned `word_ls`.
`hol4_word_le` proves the [sign-bit equation][order] for any width.
`Ops.matches_word` assumes an equivalence with a bit vector and the three
operation equations. `int32_exact` proves that for `k < 2^31` a hit has
signed value exactly `input.toInt - k`. Larger numerals can wrap.

The [kernel example](../../../Silmaril/Logic/Lem/Pattern/Number/Examples/Thms.lean)
links reduced preludes and a parsed match with offsets 15, 7 and a wildcard
under both Standard policies. `equation` proves the ordered result for
every input. `split_eq` proves equality with [Lem's split][split] at 7
followed by a test at 8 on the residual. `targets` gives the HOL4 and
Isabelle readings of the respective saved bodies at every input and
for any HOL4 vocabulary and stem. On −1 both arms miss. Unsigned order
would enter the first arm.

The pin uses [successor patterns][small] for some small offsets and can
[enumerate the excluded values][split] instead of testing order.
For `x + 1 -> x | _ -> v` at −1, pinned OCaml returns −2 and the signed
guard returns −1. The prover printers retain `SUC` and `Suc` on the word.
The equations concern induced target models. They do not certify these
printed files or every optimization of a pattern matrix.

## Reproduction

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Number.Examples.Thms +Silmaril.Logic.Lem.Pattern.Number.Tests
bash tests/lem/patterns.sh
```

The [differential test](../../../tests/lem/NumberOffsets.lean) loads the
complete pinned Bool, Basic_classes and Num files with the existing logical
supplies. It compares the first-match, nested pair and zero-offset results
on 35 inputs with compiled OCaml, checks both prover printers and tests
the small-offset discrepancy. See the [pattern guide](lem-patterns.md)
for build prerequisites.

[typing]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1158-L1163
[names]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/external_constants.ml#L60-L62
[num]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L724-L875
[overload]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L464-L472
[order]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml#L4548-L4553
[split]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1049-L1145
[small]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1957-L2046
