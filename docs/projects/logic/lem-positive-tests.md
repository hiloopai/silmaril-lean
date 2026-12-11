# Lem's reference-positive tests

Run the [central checkpoint](../../../tests/lem/checkpoint.py) from the
repository root. It fetches a fresh checkout at the [Lem pin][lem]
and builds the reference compiler and the Lean checker. See the
[prerequisites and supply contracts](lem.md#whole-file-checkpoint).
On Linux the following command uses a temporary native build of the
checker. It does not invoke either target prover.

```sh
python3 -B tests/lem/checkpoint.py --tests --native --supplements --out /tmp/positive.json
```

An optional positional argument names a local Git repository containing
the pin. The script checks the original imports, compares the full
location-free AST with the reference parser and projects each target
independently. It runs the library roots as well so that inventory,
primitive, claim and installation checks can use the same source
records. There are no rewritten tests or import facades in this run.

## Reading the result

A positive is a test for which the pinned compiler prints its checked
environment. HOL4 and Isabelle each accept the same 16 of 33 tests.
The reader checks the identities of the 16, the emission decisions,
all 415 top-level declaration sites and the excluded indices. It
does this independently of the link policy. All 16 roots are active.
`omittedTests` records both decisions for the other 17, including
`basic_pats`. The printers emit 13 of the 16 on HOL4 and 14 on
Isabelle. Both fail to emit `out10` and `basic_exprs`. HOL4 also
fails to emit `basic_type`. Printer success says nothing about
acceptance by a target kernel.

The two regular profiles remain in `standard` and `mathematical`.
Neither links an intact positive test at the [arithmetic revision][revision].
Use `supplied` only for a closure with the named additional
interpretations. These include guarded `unfoldr` with the empty list
off its termination domain, all 312 Machine_word widths, and on HOL4
the constant empty list for the arbitrary ordered-list function.
That function does not enumerate nonempty sets. Linking records
obligations without evaluating or proving them.

To see the first diagnostic or job counts for each root, along with
the number of inactive top-level declarations, run

```sh
jq -r '.roots[] | select(.group == "tests") | . as $r |
  ("hol","isabelle") as $t | .[$t] |
  (.supplied // .mathematical) as $s |
  [$r.path, $t, .upstream.emitted,
   (.participation.declarations - (.participation.active | length)),
   $s.phase, $s.rootJobs, $s.jobs, $s.file, $s.line, $s.message] | @tsv' /tmp/positive.json
```

## Assertions on original sources

The supplemented run requires every remaining test diagnostic to be
in its own root. For a successful link the common reader checks the module closure,
selected claims and job count. The test assertions also require runtime
separation from type-only names. The following root counts apply to
both selections. A job may be a definition, an installation or a
claim. A type-only installation contributes one job.

| Original test | Root jobs | What the reader checks |
| --- | ---: | --- |
| [classes3][classes3] | 4 | Selected methods, definitions, type-only installations and instance site |
| [coq_exps_test][coq] | 28 | 24 ordinary values in order, three type declarations and the [qualified empty set](../../../Silmaril/Logic/Lem/Classes/Adapter/RestrictionTests.lean) `aa : forall 'a. SetType 'a => set 'a` |
| [indreln2][indreln] | 3 | The datatype and two relations. See the [independent arithmetic comparison](lem-indreln.md#all-original-imports). |
| [pats][pats] | 9 | Eight original function names and the datatype job |
| [types][types] | 17 | Root count across aliases, records, variants and values |
| [identifiers][identifiers] | 16 | Root count including jobs in nested modules |

In `classes3`, both selections keep `method_all` first. HOL4 keeps
`method_hol` second and defines `inst_hol`. Isabelle keeps
`method_isa` second and retains only the signature of `inst_hol`.
Both retain only the signature of `inst_coq`. The Coq printer is
inactive on both targets. The source has seven top-level declarations.
Six are active on HOL4 and five on Isabelle. Method selectors inside the
class are counted separately from these top-level sites. [Method checking](lem-classes.md#target-specific-methods)
explains how all source fields are checked before projection.

## Remaining coverage

With the six required links, the other ten original tests exercise the
following boundaries. The reader reports the current first diagnostic
and permits new successes.

- `classes2` uses recursion on a polymorphic binary tree with a
  class-constrained leaf. `pats3` has a completely unconstrained
  parameter and a ground result in a match arm. `basic_type` starts
  its values with an anonymous type annotation.
- `exps`, `basic_exprs` and `do_notation` contain refutable local or
  formal patterns. The explicit completion for do blocks is separate.
- `basic_typedefs` mixes an opaque type with aliases and constructors.
  `out10` uses a locally declared term type in a relation with a witness.
- [`coq_backend_skips`][skips] includes a function on the datatype
  itself as a constructor field. With injective constructors and full
  functions this would inject its powerset into the carrier.
  [`coq_test`][coqtest] redeclares `bool` and later ends with a mutual
  recursive group with no base constructor. Its free inductive
  interpretation gives empty carriers.

## What fixes the arithmetic types

The [manual][manual] permits pattern parameters, local definitions
and ascriptions. The compiler reports
`test3 : forall 'a. (Num.NumAdd 'a) => ('a * 'a) -> 'a` for
[exps][exps]. In [coq_exps_test][coq] it reports `m : list nat`
and `z : (nat * nat * nat)`.

- [`proposeWith_function`][class] gives a single function arm the
  same qualified scheme proposal as its pattern lambda. A projection
  unresolved as a dotted global stays with the receiver checker.
- [`hintsIn_cons`][class] uses the actual scoped operator when
  ordinary resolution stops. [`ascriptionInputs_iff`][class]
  characterizes typing of the ground ascription in the inference
  view. Both types equal the lowered annotation, and the ordered
  dictionary inputs are exactly those of the operand.
- [`constrainMixed_lambda`][patterns] introduces a fresh arm scope
  for each curried parameter. The local function and its uses share
  constraints. [`Shape.solveClosed_iff`][patterns] accepts exactly
  the solvable problems with a unique assignment to every allocated
  variable. Even a constrained type still needs the actual dictionaries,
  grouping evidence for ambiguous products and coverage of the original
  patterns.

The [small arithmetic regression][tests] proves by kernel reduction
that the original pair function on HOL4 returns `add x y` for every
pointed carrier and binary operation. It checks both selections for
`z = (1,2,4)`, the sum of three arguments, record projections, a
Boolean dictionary, and a shadowed scalar-valued cons method. It
rejects unresolved numerals, a conflicting regrouping and missing
dictionaries. These small imports and proofs are distinct from the
intact executable observations above.

For [exps][exps] the replay requires a complete link or a first link
diagnostic in the root at or after the constructor let on line 53.
The parameter `(x, [])` on line 114 excludes nonempty lists. A
fallback for a refutable pattern changes the policy. In particular
the [completed do-block replay](lem-sugar.md#refutable-do-patterns)
uses a separate interpretation and is excluded from the shared
count. The diagnostic line is only a regression check. It does
not certify the preceding declarations.

[revision]: https://github.com/hiloopai/silmaril-lean/commit/dde192e1101cbcf40404dbf1eca8dbf77acc2d2a
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L344-L474
[classes3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes3.lem
[coq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_exps_test.lem
[exps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem
[indreln]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln2.lem
[pats]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats.lem
[types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/types.lem
[identifiers]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/identifiers.lem
[skips]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_backend_skips.lem
[coqtest]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem
[class]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Thms.lean
[patterns]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Classes/Adapter/ArithmeticTests.lean

## Anonymous formal types

In [`basic_type.test1`][anon], the parameter is `(x : _)`. The
[reference checker][anon-check] allocates a fresh variable at each
hole and equates the ascription with the pattern. For a whole hole
on a simple binder, `Elaboration.domainIn_wild_iff` gives exactly
the domains of the bare variable. The ordinary resolver can therefore
generalize the identity. The [regression][anon-test] proves its value
for every pointed carrier and input on each selection.

A partial domain such as [`Relation.rel _ _`][acyclic] retains both
the qualified name and its argument order. `PartialDomain.read` numbers
the holes, checks the resulting template using the original type
namespace and requires each hole to occur after alias expansion.
Structured inference reserves a fresh interval per formal and unifies
each template with its domain. In the PPC example the signature of
`Relation.transitiveClosure` equates the two endpoints. Installation
checks the original formal against the inferred arrow and resolves
the body with its class requirements. For any checked template and
domain, `PartialDomain.Forms.unique_args` proves uniqueness of the
substitution. An explicit arrow can also supply the domain.

The partial rule requires an unambiguous Core grouping. It declines
hidden arguments, mixtures with named type variables, backend
quotations, and holes in numeric positions. It does not extend the
type language of signatures or expression ascriptions.

[anon]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_type.lem#L15
[anon-check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1013-L1040
[acyclic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L147-L149
[anon-test]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Structured/PartialTests.lean

## Free parameters in annotated matches

In [`pats3`][annotated], the result ascription fixes the numeral
carrier while some inputs remain unconstrained. Local inference
still needs a unique solution on the allocated interval. At file
scope the checker can quantify a residual only when it occurs in the
full exported type. [`Table.generalize_instances`][patterns] identifies
the instances of a successful proposal with exactly the interpretations
of unifiers of its finite equations. `Solution.determines` explains
the visibility check. An annotated proposal also requires ground type
formation and unambiguous grouping. The checker lowers each original
arm, including those after a catch-all, and separately checks coverage.

The [arm regressions][arm-tests] prove the original `test7` projection
on HOL4 with reduced numeral imports for any pointed second carrier.
They check `test4`, `test6`, `test7` and `test8` on both selections.
The same solver takes equations from patterned formals. In
`test28` the zero guard fixes one slot, in `test39` the addition
fixes the list element, and in `test53` the unused slot stays
polymorphic. The first two require separate completion on a miss.
The three Boolean guards of `test12` and `test15` miss exactly
`(true,true,true)`. Inferring the argument types does not fill that gap.

[annotated]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L22-L105
[arm-tests]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Tests.lean
