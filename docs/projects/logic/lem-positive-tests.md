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
The ordinary mathematical profile handles `basic_type` without extra supplies.
If `supplies` is present, `supplied` records a separate attempt with
the shared guarded `unfoldr`, 312 Machine_word widths and, on HOL4,
the arbitrary ordered-list function. Off the finite-trace domain
`unfoldr` returns the empty list. The chosen HOL4 function always
returns the empty list, so it does not enumerate nonempty sets.
The `classes2` trial enables the checked binary fold and `pats3` enables
checked unsigned recursive clauses. Each adapter handles declarations
only in its own root. The `basic_typedefs` trial supplies three
abstract carriers, each at its original qualified name.

For four tests, `completion` names additional interpretations of
pattern misses. They apply only in the named test file. The same
imports and supplies are used for each run. Only `completed` records
the outcome under these interpretations. Linking records obligations
without evaluating or proving them.

To print each strict result, candidate completion, inactive count
and diagnostic, run

```sh
jq -r '.roots[] | select(.group == "tests") | . as $r |
  ("hol","isabelle") as $t | .[$t] |
  ((if .supplied then "supplied" else "mathematical" end),
   (if .completed then "completed" else empty end)) as $m |
  .[$m] as $s |
  [$r.path, $t, .upstream.emitted,
   (.participation.declarations - (.participation.active | length)),
   $m, $s.phase, $s.rootJobs, $s.jobs, $s.file, $s.line, $s.message] | @tsv' /tmp/positive.json
```

## Typed readings

The same command requests a [Whole reading][read-positive] of each
successful test history, including the partial Out10 history in
`refutation`. A rejected datatype group has no such history. Source
selection, named supplies, optional `completion` and `phase` retain
their meanings. The checkpoint requires complete readings for all
13 successful links, including their imports. It also requires a
certificate on the separate, restricted Out10 history. Neither
rejected datatype group receives a certificate.

* `typed.certificate` records whether [`ReaderAt.readBuild?`][build-read]
  returns a `Whole.Certificate` for this exact build. The certificate
  retains the reader's chosen terms and trees for values and claim
  bodies. For installations it certifies the existence of matching
  operands satisfying the selected contract.
* `typed.rootRead` records whether `ReaderAt.readings?` returns the
  issuing file's complete set of typed readings. For a decline the
  [shared report][read-jobs] visits every job in its preceding world.
  `rootMatched` counts the jobs that matched. `exceptions` lists
  the other jobs by zero-based index, kind, source line and column.
* `typed.imports` gives each dependency's filename and the result
  of `ReaderAt.code?` in link order. A false entry means at least
  one job in that file lacks a reading with this reader. It does
  not identify all the missing jobs of that file.
* `typed.truth` is null. No claim is issued in these test roots.
  Imported claims are neither evaluated nor assumed true.

The [checkpoint assertions][bounds] verify the import order and account
for every issued root job. For each policy the summary distinguishes
reading the whole root from reading the entire closure and counts
successful certificates. `inspect_eq` proves for every reader and
linked build that the observed flag and file results equal the
independent certificate and file checks. On success one traversal
suffices. On failure the checker still visits each file. The
partial counts concern only Out10's reduced interface.

The checkpoint requires every job of each of the 13 linked test
roots. The [local binding reader][local-lets] recovers
the original tuple and function lets. In `pats3.test36` the local
function has a refutable singleton-list parameter. The grant applies
to that parameter, leaving the local binding itself strict. The
[binary fold reader][binary-read] checks the `classes2` recursive
installation with its preceding dictionary and fold components.
The [clause reader][clause-read] checks the three independent
functions and the interleaved group in `pats3`. Only the
parameter grant is available to that reader. Both extra readers
are restricted to the issuing file by `inFile_outside`. The
[Out10 reader](lem-recursion.md#substitution-and-reduction-in-out10)
covers the substitution and all the original reduction operands.
The checkpoint uses `Out10.Written.withOrdinary` to check all five
root jobs and all 17 imports of this partial history.
It keeps the total selector refutation separate from successful links.

The [kernel regression][boundary] withholds the reader for an
imported type and still checks the client and the following library
value. Restoring the reader recovers the certificate on both
selections. Another import has a signed fold and an unsigned
recursive match. The client gives an independent unsigned clause
the same name as the match. Both readers are needed for the
certificate. The runs on the intact corpus
are executable observations.
For a successful root check, `rootReady` uses `Row.Reading.matched`
to prove that every root job has a matching source tree. Using this
result in a kernel proof also requires evidence of that computation.

The ordinary profiles use the Standard installation bundle and the
[numeric client reader][numeric-client] for expressions. It checks the
family, inferred sizes and emitted symbol at a use of a sized function.

The [library bundle][bundle] uses the actual prepared carriers, policy
component and hooks. [`Supplied.withOrderedOver`][supplied-read]
carries the original ordered operation through the inclusion into
the containing policy. The [test selectors][selectors] authorize
the [shared recursion reader][local-rec] at an individual installation.
A binary fold needs a unary leaf and a binary node in that order.
Unsigned clauses require every member's name to be available. The
[installation policy][clause-policy] also records the adapter's
existing exclusion of a match or conditional as a singleton body.
This matters for the unsigned helpers in List and Word. In particular
[`integerFromBoolListAux`][word-aux] has a monomorphic saved body.
`Clauses.reference` retains the full `Step` judgment.
`forgetSearch` embeds the installation policy into this reference
policy. `Rows.eligible` covers every interleaving of a group.
The selectors decline when these necessary conditions hold.
`binary_declines` and `clauses_declines` prove that an installation
admitted by the competing rule cannot pass its selector. Neither
selector uses a filename or a list of permitted identifiers.
The extra recursive policies preserve Standard authorization of
headers. Pattern completions and the do primitive change no
declaration rules. The [relation permissions][relation-policy]
prove that the shared library supplements cannot override an inductive
declaration. They do not authorize Out10's refuted total mode.

To inspect the effective policy and the outstanding work per selection,
run

```sh
jq -r '.roots[] | select(.group == "tests") | . as $r |
  ("hol","isabelle") as $t | .[$t] |
  (if .refutation then "refutation" elif .completed then "completed"
   elif .supplied then "supplied" else "mathematical" end) as $p |
  .[$p] as $s | $s.typed as $q |
  [$r.path, $t, $p, $s.phase, ($s.kind // ""), (.completion // [] | join(",")),
   $q.certificate, $q.rootMatched, $s.rootJobs, ($q.exceptions | tojson),
   ([$q.imports[]? | select(.[1] == false) | .[0]] | join(",")),
   ($q.truth | tojson)] | @tsv' /tmp/positive.json
```

[read-positive]: ../../../tests/lem/positive/Reading.lean
[build-read]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Readings.lean
[selectors]: ../../../tests/lem/positive/Imports.lean
[local-rec]: ../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Local/Read.lean
[clause-policy]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Source.lean
[word-aux]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L173-L178
[read-jobs]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Report/Thms.lean
[bounds]: ../../../tests/lem/checkpoint.py
[clause-read]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Written/Read.lean
[binary-read]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Written/Read.lean
[local-lets]: ../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Local/Original.lean
[boundary]: ../../../tests/lem/positive/Boundary.lean
[supplied-read]: ../../../Silmaril/Logic/Lem/Library/Whole/Supplied.lean
[bundle]: ../../../Silmaril/Logic/Lem/Library/Whole/Defs.lean
[numeric-client]: ../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Clients.lean
[relation-policy]: ../../../tests/lem/positive/Relations.lean

## Assertions on original sources

The supplemented run requires every remaining test diagnostic to be
in its own root. For a successful link the common reader checks
the module closure, selected claims and job count. The test assertions also require runtime
separation from type-only names. The following root counts apply to
both selections. A job may be a definition, an installation or a
claim. A type-only installation contributes one job.

| Original test | Root jobs | What the reader checks |
| --- | ---: | --- |
| [basic_type][anon] | 25 | Fourteen ordinary values, three constructor families and five indexed values |
| [basic_typedefs][typedefs] | 23 | All 31 type bindings, 17 constructors, three supplied heads and a later client |
| [classes2][classes2] | 11 | Original declaration sites, constructors and constrained binary fold |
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

The [inactive signature reader][inactive-spec] verifies a type-only
publication against the source signature and the other target's
adjacent body or printer. It checks vacancy in both runtime tables
and accepts only the identity extension. `Header.absent` uses
`Build.noImplementation` for any prefix of a separated build containing
that job. There is no operand tree for the absent body and no assertion
about its value. An awaited empty directive or a class-qualified
signature needs a different contract.

[inactive-spec]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Inactive/Whole.lean

## Interpreting abstract types

The [original mixed declaration][typedefs] contains the abstract
`t24`, the alias `t25 'a = t24 * 'a` and `C17 of t25 t24`. The last
declaration introduces `t22` and `t23`. Lem assigns these three
abstract types neither constructors nor target replacements. The
[checkpoint choices][supply] give `t22`, `t23` and `t24` the carriers
of Booleans, integers and naturals respectively. Their Core types
retain the three distinct qualified names. The regular profiles
remain unchanged.

[`Standard.Opaque.prepare`][prepare] reserves the client's qualified
operators in the carrier table before allocating the usual datatype
groups and relation witnesses. It reuses `Elaboration.Opaque.Client`
with no selected printer. A supply alone puts no name in scope.
Pass the resulting `Protected` certificate to `hooks` with the
original installer. Check `published` on the linked exports, including
unused heads. [The laws][protect] identify the empty preparation with
Standard, characterize the allowed declaration and establish the
supplied meaning at every argument in the linked world. The
[rejection tests][protected-tests] include a conflicting arity, an
undeclared name, a library head, a selected printer and a function
that confuses `t24` with `nat`.

After checking the intact root, the replay links a separate client
with `linkAfter`. It passes `(7, 11)` to `C17`, recovers both fields
in order and checks the public scheme of the identity on `t32 2`.
The nested vectors have widths 64, 32 and 34 from the outside in,
with element type `Basic_typedefs.t29`. These client jobs are
excluded from the root count. The [kernel example][trip] takes the
dependent part of the mixed group and the final declaration. For
arbitrary pointed carriers it proves constructor inversion at
**every** pair in the parsed client and both induced target
readings. It uses the existing datatype model's selector law.
This comparison concerns the source interpretation. For example,
the final group is emitted as a datatype without constructor
definitions. Both native parsers require an equals sign there.

[typedefs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_typedefs.lem
[supply]: ../../../Silmaril/Logic/Lem/Standard/Opaque/BasicTypedefs.lean
[prepare]: ../../../Silmaril/Logic/Lem/Standard/Opaque/Defs.lean
[protect]: ../../../Silmaril/Logic/Lem/Standard/Opaque/Thms.lean
[protected-tests]: ../../../Silmaril/Logic/Lem/Standard/Opaque/Tests.lean
[trip]: ../../../Silmaril/Logic/Lem/Standard/Opaque/Examples.lean

## Partial patterns and remaining coverage

On each selection nine intact tests are required to link with strict
coverage. Four others must fail at a specific refutable pattern with
these same rules. All four must link under their separate opt-in policies.
The reader counts those runs under
`completed-attempts`, `completed-ok` and
`completed-gained-over-supplied` in the per-group summary.

| Root | Strict rejection | Required outcome with completion |
| --- | --- | --- |
| [exps][exps] | Line 114, parameter `(x, [])` | 89 jobs including `test67a` and `test81` |
| [do_notation][do] | Line 50, do pattern | Nine jobs including all six do blocks |
| [pats3][annotated] | Line 79, Boolean match | 64 jobs with all 62 values and both offset schemes |
| [basic_exprs][exprs] | Line 28, single-row function | 72 jobs, including the one-parameter Boolean body of `test58` |

The guarded constructor let on line 53 of `exps` needs no fallback.
[Its proof][guarded] gives the value 2 and describes both outcomes
of the parameter on line 114. On a hit it returns the first component.
On a nonempty list the optional semantics returns that carrier's point.
Similarly, [do completion](lem-sugar.md#refutable-do-patterns)
selects the point of the result type on a miss. These choices do not
establish a particular prover's value for an unspecified expression.
For `basic_exprs` and `pats3`, apply the match, parameter and
[ordered function](lem-patterns.md#ordered-rows-in-a-partial-function)
policies together. Like `coq_exps_test.aa`, the empty set
`basic_exprs.test53` uses a `SetType` dictionary. The reader requires
its qualified installation at line 92 and the four qualified
comprehensions at lines 86–89. It checks the original names and
dictionary metadata separately from the ordinary definitions. In `basic_exprs.test58` the unused binder in
`exists x y . x` contributes a type parameter. The reader checks
the arity and Boolean result of the saved body without evaluating
it. The [independent proof](lem-sugar.md#a-type-parameter-absent-from-the-boolean-result)
uses the carrier’s point for the second witness. A diagnostic
position alone does not certify the preceding declarations.

For `pats3` the [authenticated singleton let][singleton] gives 4
on its literal initializer. The [clause proof][clauses] checks the
interleaved definitions of `test44` and `test45`. The [last
declaration][offset] uses `Num.natural`, a distinct type from `nat`
even though both have natural-number carriers. The reader checks
the installation sites of all three type declarations and all four
recursive jobs, the inline `test46` and the 56 ordinary definitions
in source order.
It resolves `test61 : nat -> string` and `test61a : Num.natural -> string`
at their canonical keys and checks their saved schemes. It evaluates
both scalar functions at 14 boundary inputs and compares the strings
to an independent partition of the domain. At 40 the literal row
wins over the offset 31. At 50 the first offset wins. The
[ascription and matching laws][offset-proof] explain the domain
selection and each offset guard.

The [binary fold comparison][count-proof] proves the leaf and node
equations at the selected class dictionary. Replacing the recursive
call on the left child by a call on the parent would admit no total
solution when some leaf has positive weight.

### Reading a completed body

[Pattern.Source.Completion.propose][point-read] takes separate permissions
for explicit matches, patterned lambdas and ordered `function` rows.
Each permission requires inclusion of the corresponding rule in the
actual policy. There is no permission for a local let. The ordinary
reader retains its coverage condition.

The proposal uses the existing resolver, per-arm scopes and pattern
compiler. It compares the resulting term with the issued term.
`Read.Proposal.read?` visits every child, including the scrutinee
and shadowed arms. [`Completion.licensed`][point-law] justifies
the resulting lowering. `Completion.realizesAt` identifies its
denotation at every type assignment in the linked model with the
existing ordered interpretation, including the point on a miss.
A reading supplies a typed expression tree. It makes no assertion
about the truth of a claim.

[Kernel tests][point-tests] read the isolated original `exps.test81`
and check both outcomes at arbitrary type assignments. They also
check an overlapping function and an explicit match under both
selections. Permission for parameters alone declines both other forms.

The [checkpoint reader][read-positive] passes only the test filename
to [`Completion.Listed.reader`][point-listed]. The ordinary
guarded reader still has first choice. For an optional reading,
`Listed.Tag.permitted` identifies the issuing filename and checks
both endpoints of each operand span in `Listed.spans`. This includes
every pattern and body in a match, the parameters and body of a
lambda, and the module path, bindings and result of a do block.
For a recursive installation, `clausePermit_iff` grants the
parameter rule exactly when the original grant succeeds and the
same location check passes. These checks use the parser's logical
filenames, which line directives can change.

A refutable `do` also needs an explicit inclusion of the result
point in the incoming basis. [`pointBasis_reference` and
`symbol_value`][point-whole] identify that primitive before and
after linking. `Listed.licensed` and `Listed.realizes` cover
ordinary and optional expression nodes in the same tree.

The [checkpoint regression][boundary] moves the closing parenthesis
of a refutable parameter to a different file by line directive,
then restores the original filename for the body. Both an ordinary
definition and a recursive installation still link. Both readings
decline. Keeping the endpoints in the test restores the certificate.
[Further tests][point-listed-tests] check a later match arm across
imports. The [single-file tests][point-whole-tests] withhold grants
and distinguish two symbols for the same point. Only the symbol used
by the compiled `do` is accepted.

[point-listed]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Listed.lean
[point-listed-tests]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/ListedTests.lean
[point-whole]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Whole.lean
[point-whole-tests]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/WholeTests.lean
[point-read]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Read.lean
[point-law]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Thms.lean
[point-tests]: ../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Tests.lean

## Refuted obligations

The remaining three roots have a separate `refutation` record on
each selection with `--supplements`. The reader requires
`phase = refuted` and preserves the actual strict diagnostics.
It counts one `refuted-with-witnesses` and two `refuted-datatypes`.
These counts are disjoint from all strict links and pattern completions.
Of the nine strict links, one uses the ordinary mathematical profile
and eight use the explicitly listed additional interpretations.
No interpretation of a refuted obligation is supplied.

- [`out10`](lem-recursion.md#substitution-and-reduction-in-out10)
  requests a pure `eval : input -> output`. Both printers stop at
  `ctx_app_arg`. The ordinary link stops earlier at the substitution.
  Using the same mathematical preparation on all 18 inputs,
  `Out10.linkRefuted` checks the original substitution, three rules
  and witness package. The reader checks the jobs of this partial
  development, including the predicate, witness constructors and
  checker, and requires `eval` to be absent from both runtime tables
  and public resolution. Only applications can step. A variable
  therefore refutes a selector required to return a successor on
  every input, including in the two induced target interpretations.
- In [`coq_backend_skips`][skips], `C2` takes a Boolean and `C3`
  takes a function on the datatype itself. [`noFullC3`][limits]
  applies the existing Cantor obstruction. If `C2` is injective,
  `C3` cannot inject the full function space into the carrier.
- [`coq_test`][coqtest] redeclares `bool` and ends with the
  [mutual group][mutual] `x 'a = N of y 'a` and `y 'a = O of x 'a`.
  At any fixed argument, [`emptyXY`][limits] applies simultaneous
  induction to the two constantly false predicates. Neither carrier
  can have a point. The earlier name conflict and the absence of
  a free inhabited model are independent.

The [datatype checks][refutations] inspect the active final group
directly in each original parse. They run `declareAll` and
`lowerType` in an isolated scope with the standard Boolean type
and the group's own heads. `arrow?` certifies formation of the
two obstructing fields and rules out joint injectivity.
`mutual?` checks that the two unary constructors are the only
alternatives and keep the same parameter. It rules out simultaneous
induction for pointed Core carriers. The [kernel tests][ref-tests]
include nearby groups that do not meet these criteria.
These checks neither install the groups nor certify the preceding
declarations. In `coq_test` the diagnostic at line 40 and the
checked group at line 61 refer to different declarations.
The results leave other function spaces and non-inductive semantics open.

[refutations]: ../../../Silmaril/Logic/Lem/Datatype/Source/Refutations/Defs.lean
[ref-tests]: ../../../Silmaril/Logic/Lem/Datatype/Source/Refutations/Tests.lean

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

[classes2]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes2.lem
[do]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/do_notation.lem
[exprs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem
[singleton]: ../../../Silmaril/Logic/Lem/Pattern/Partial/Pats3.lean
[clauses]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Pats3.lean
[offset-proof]: ../../../Silmaril/Logic/Lem/Pattern/NominalNat/Thms.lean
[offset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L303-L323
[count-proof]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Classes2/Named.lean
[guarded]: ../../../Silmaril/Logic/Lem/Pattern/Partial/Exps.lean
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
`(true,true,true)`. The [named counterexample][gap] proves strict
rejection and the value zero at that input for **both** saved bodies
under match completion. It proves the same equations for their HOL4
and Isabelle readbacks. These are Lean proofs about the induced
target interpretations on reduced numeral imports.

Run the proof examples independently with

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Completion.ListedTests \
  +Silmaril.Logic.Lem.Pattern.Source.Completion.WholeTests \
  +Silmaril.Logic.Lem.Pattern.Source.Completion.Tests +Silmaril.Logic.Lem.Pattern.Partial.BooleanGap \
  +Silmaril.Logic.Lem.Datatype.Source.Refutations.Tests +Silmaril.Logic.Lem.Recursion.Examples.Out10.Targets \
  +Silmaril.Logic.Lem.Standard.Opaque.Examples +Silmaril.Logic.Lem.Standard.Opaque.Tests
```

[limits]: ../../../Silmaril/Logic/Lem/Datatype/Source/BackendTests.lean
[mutual]: lem-datatypes.md#changing-parameters-in-a-recursive-group
[gap]: ../../../Silmaril/Logic/Lem/Pattern/Partial/BooleanGap.lean
[annotated]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L22-L105
[arm-tests]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Tests.lean
