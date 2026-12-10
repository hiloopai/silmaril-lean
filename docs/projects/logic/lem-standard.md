# Link Lem files and transfer named claims

Use [`Silmaril.Logic.Lem.Standard`][api] (re-exported by `Silmaril.Logic`) for proofs or
[`Standard.Defs`][client] for the executable client. Pick `.hol` or
`.isabelle` to select declarations. Supply the complete import closure as
filename/text pairs. The existing [file linker](lem-elaboration.md) resolves
imports, orders dependencies, checks each active declaration in its preceding
scope and retains the typed chain. No per-file policy or external search path
is needed. For inlining through primitive installations and checking deep
HOL4 or Isabelle/HOL interpretations of foreign sites, see the
[native target guide](lem-verified-targets.md).

```lean
module
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

open Silmaril.Logic.Lem

def files : Elaboration.Sources := [
  ("use.lem", "import Bits
    assert someOn : exists (x MEM Bits.flags). match x with false -> false | true -> true end
    assert allOn : forall (x MEM Bits.flags). x"),
  ("bits.lem", "let flags = [false; true]")]

def observe (t : Surface.Target) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t files).map fun d =>
    d.development.claims.map Elaboration.Claim.run

#guard (observe .hol).toOption == some [true, false]
#guard (observe .isabelle).toOption == some [true, false]
```

A false claim is a successful observation. An error carries a source span and
a diagnostic. The [kernel-checked example][example] proves the parse, link
and two observations for a named pair of files, then proves entailment for
one claim and failure of entailment for the other in both target rooms.

## Use the same development across clients

| API | Result |
| --- | --- |
| `Standard.linkSources target sources` | `Linked target sources` with `.source.parsed`, `.source.inputs`, `.prepared` and `.development`. |
| `Standard.linkFiles target files` | A prepared table and a `DevelopmentWith` indexed by the supplied ASTs. A caller using this route supplies any required parse evidence. |
| `Standard.linkSources target sources (some Standard.fullPredicates)` | The same client with classical structural equality and quantification. `linkFiles` accepts the same argument. |
| `Standard.linkSources target sources (some Standard.fullPredicates) (some (Standard.fullReals target))` | Also interpret Num's mathematical real operations. Use `none` in the third position if the files need only arithmetic. |
| `Standard.prepare target files` | A carrier table, policy and hooks for all files in the batch. |
| `prepared.start sources` | Link a dependency-closed prefix on that table. |
| `Standard.linkAfter linked more` | Link only the new files. The result certifies the concatenation of the original named inputs and the new ones. |
| `linked.specialize path sizes args expected` | A typed import of an unqualified numeric family, including sizes absent from the result type. Both arities, constraints and the closed type must agree. |
| `linked.specializeQualified path sizes args expected` | A typed import at the source type of a class-qualified numeric family. The final inventory supplies the dictionaries in declaration order. |
| `linked.signature` | The [pinned development](lem-development.md) used by both target institutions. |

The [shallow Lean macros](lem-shallow.md) `lem_standard%`, `lem_prepare%`,
`lem_start%` and `lem_resume%` use this client. For native values, pass
`.development` to `lem_export%` or the shallow lookups. Use `Claim.run` to observe the designated runtime.
The generic model used by `Claim.value` can interpret primitives differently.

Prepare the **whole batch** first when a later file declares a new datatype
or witness. For instance, parse `base ++ client` with
`Elaboration.parseSources`, call `Standard.prepare`, then `p.start base`
and `Standard.linkAfter d client`. This preserves earlier definitions without
replaying them. A carrier-changing continuation requires a fresh whole-batch
link. Preparation alone installs no values and gives no visibility to an
unimported declaration.

## Checking with full predicates

The executable default has no interpretation of quantification over an
arbitrary carrier. In proofs, use `some Standard.fullPredicates`. To stage
a check, leave `q : (D : Core.TypeModel) → Standard.Predicates D` abstract
and pass `some q`. Its proof identifies the interpretation with universal
quantification over **all** elements. Both the equality installer and the
quantifier checker use the same primitive in the current world. It can
be compared at a fixed scheme without evaluating a predicate. For an
incremental link, use `prepare target files (some q)` or start with
`p.withPredicates (some q)`. Continuations inherit that choice.

A proof of `(Standard.linkFiles t files (some q)).isOk = true` can reduce
even when the values of the exported functions cannot. Given certified
parses and the resulting batch, `Standard.linkSources_of_files` identifies
the exact named link. Checking a particular file can still require
evaluating Boolean equations, for example to justify a replacement.
Do not infer truth of a claim from success of the checker.
The [regression][tests] quantifies over functions and uses the exported
equality law on functions `Nat → Bool` without a decision procedure.

A selected empty representation confirms a preceding specification at its
scoped type. Imported aliases keep its canonical key. Inactive methods may
refer to the signature in their private checking context. Active references
fail. Such a site has no replacement body and no runtime symbol.

The [inline default rule](lem-directives.md#an-unavailable-inline-default)
is already included. For a fresh local specification an unrestricted inline
may refer directly to an unavailable key of a compatible type. The very
next declaration in that lexical block must explicitly select this target
and implement the same name. The linker checks its body against the original
signature. This also works in a nested module in a later file. Files from
carrier preparation cannot authorize a deferral. An implemented default
still needs an agreement proof for its replacement.

`Prepared.verifyAt` first tries the common directive checker. For
`Maybe.fromMaybe` it can expand the saved definitions once and compare
the result with the original match. [List verifiers](lem-lists.md#automatic-empty-list-test)
cover `null`, `reverseAppend`, `partition` and `splitAt`. For
`null` the full predicate interpretation and pattern tests come from
the preceding world. The visible class inventory supplies candidate
factory keys. The verifier must prove that the actual method used by
the replacement computes structural equality. A key alone is insufficient.
All of these checks return evidence at the original scheme before the
linker updates the preferred expansion.

## Mathematical numbers

The fourth argument of `linkSources`, `linkFiles` and `prepare` selects
the real catalogue for the entire development. Both optional arguments
default to `none`. Use `some (Standard.fullReals target)` in proofs.
The [operation list][fields] uses exact reals. For a negative argument
HOL4's square root has no witness and the client selects zero. Isabelle
returns the negation of the square root of the opposite argument.
An arbitrary supplied `RealModel target` must prove equality of its
whole list with that interpretation on every carrier table.
`RealModel.eq_full` and `Predicates.eq_full` identify certified supplies
with the canonical ones.

The `Num.real` head always denotes Lean's `ℝ`. Without the supply,
checking an external real specification fails. The unused `float32`
and `float64` heads denote bit patterns of their respective widths.
The original unresolved type printers are retained in `foreignSites`.
No floating-point arithmetic or native interpretation of those printers
is provided.

## Carriers and dispatch

The [prepass][carriers] fixes the scalar library, length-indexed vectors,
characteristic sets, partial maps, exact rationals and 32- and 64-bit words.
It selects the declared machine-word width, reserves
relation witness layouts, then uses
`Datatype.Adapter.prepareOver` to allocate nominal groups, records and
transparent aliases in dependency order. Only declared names enter scope.
Agreement proofs refer to the final table. `Prepared.maps` and
`Prepared.words` retain the qualified heads without publishing their names.
The map carrier includes infinite domains. Its [finite-map comparison](lem-collections.md)
requires a finite domain.
`Prepared.vectors` proves `Numeric.Vector.types p.types = p.types`.
`Prepared.library`, `Prepared.numeric` and `Prepared.wordAdapter` include equality proofs for the
published `adapterAt` operations. Their executable forms move primitive
inclusions across the equality so unrelated hooks still reduce in the kernel.

- [Library](lem.md) checks external specifications and active Bool bodies.
  Uninterpreted opaque heads are rejected. [Numeral conversion](lem-classes.md)
  requires the visible inline Num class, a determined type and a selected
  dictionary. There is no default numeric type.
- [Rational, integer and fixed-width operations](lem-numbers.md) use the target-specific
  Num and Num_extra catalogues. The HOL4 profile chooses quotient zero and
  remainder equal to the dividend for signed division by zero. This pins
  one completion of the unspecified HOL4 operations. Isabelle fixes those
  same zero-divisor values. The word operations use signed comparisons
  and unsigned division. For rationals, HOL4 uses zero as the reciprocal
  of zero. Missing Isabelle operations in Num_extra are recorded without
  creating callable symbols. `Prepared.realTypes` identifies the numeric
  catalogue's carriers with the prepared table. `numberAt_eq` proves
  that moving a value and its observation separately performs the exact
  transport of the operation. `numbersAt_rules` identifies the runtime
  policy with the original catalogue policy. The existing rational,
  integer and string entries keep their positions and types.
  Keys and schemes remain reducible.
- [Machine_word](lem-words.md) selects the first canonical opaque `tyN`
  in that file. Its executable profile assigns width N to **every**
  phantom argument. A missing or second distinct width is rejected.
  The Size hook uses the same class inventory as Set and Map. Qualified
  casts and injections need a dictionary for the result index. Within
  a wrapper, the implicit index of `size` needs one rigid parameter and
  its local Size dictionary. A selected inline definition takes precedence
  over the instance method.
  Fixed int32/int64 bit operations in Word need no phantom width.
  HOL4 chooses coordinate zero for out-of-range finite indexing in field
  insertion. The noncomputable all-width model and mathematical real
  operations are outside this executable profile.
- [Set and Map](lem-collections.md) use the preceding class inventory,
  including inactive fields and ASCII aliases. Uniform operations use
  the characteristic-set and partial-map carriers. Map union prefers
  the first operand on HOL and the second on Isabelle. The Map type
  printer requires `Prepared.maps` and the selected spelling (`fmap` for
  HOL4 or `Map.map` for Isabelle). The function printers check the live
  projected scheme, formals and operand order. Operations such
  as set fold that need an additional interpretation fail at their
  specification. Structural equality needs a full predicate model,
  also absent from the executable policy.
- [Datatypes](lem-datatypes.md) and [numeric families](lem-numeric.md) share
  the ordered vector profile. Sized constructors have no ordinary entry at a
  sample width. [Patterns](lem-patterns.md) and [collections](lem-sugar.md)
  use the same [constructor, field and vector views][views].
- [Recursion](lem-recursion.md), [inductive relations](lem-indreln.md) and
  [classes](lem-classes.md) install checked bodies or packages. Their
  specialized body languages have limits. Symbolic overloads need an explicit
  signature. [Class-qualified families](lem-numeric.md#class-constraints-on-symbolic-families)
  resolve overloads before ordinary numeric calls. A varying class goal
  needs a sized nominal head and an unconditional first default. A source
  alias cannot bypass dictionary insertion or supply a hidden argument.
- [Directives](lem-directives.md) check inline equations and interpreted
  Boolean, function and HOL ordering tokens. Ordering needs the declared
  Basic_classes variant and its actual constructor keys. A recognized
  form commits even on error. The combined reservations prevent ordinary inference from
  bypassing dedicated checks. [Dispatch][dispatch] keeps backend theory
  imports and eligible external printer templates in `linked.foreignSites`.
  Annotated Num conversion printers must agree with the scoped specification.
  The [list policy](lem-lists.md) checks the exact selected printer and live
  scheme in List, List_extra and Sorting. The selected Num printer for
  HOL integer negation can use the same token as certified Boolean negation.
  Its qualified name and scheme distinguish the two. Duplicate
  representations through an alias fail. Foreign type printers and sorts
  are also reported. These sites supply no backend agreement equation.

`Prepared.externalRules` excludes plain bindings and expression steps.
`Prepared.external_iff` and `Prepared.cataloguePart` show that this
restriction preserves the catalogue derivations. An external printer
therefore cannot account for a source pattern binding.
`Prepared.importReference` and `Prepared.importBinding` give the
free global and named binding conditions for the wider import policy.
The record and pattern inversions use these facts and the absence of
premise-based import rules, independently of the number of catalogues.

The executable relation handler needs a finite or decreasing implementation.
`Prepared.logicalHooks` offers full-space semantics for plain predicates via
the same policy and the generic linker. It is noncomputable. Generated
functions still require executable implementations and result carriers.
Preparation reserves a pointed option for `Maybe.maybe` unless the input
defines the type. For the declared variant `Nothing | Just of 'a`,
the [structural adapter](lem-structural.md) supplies the proved equivalence
with `Option`. Generated modes and map lookup return actual source
constructors. A different schema cannot provide this result interpretation.

## What the proofs establish

See the [public statements][thms] for the precise hypotheses.

- `linkAfter_continues` needs success of the named continuation. One embedding
  preserves every old named claim and has bijective reduct for the pinned
  models. `Development.Continues.trans` composes these results.
- `Linked.named_targets` needs a successful canonical claim lookup with
  observation `b`. Empty-premise entailment in the pinned source and both
  restricted target institutions is equivalent to `b = true`. The HOL4
  theorem works for every name supply. Target selection fixes one source
  development before either lowering. Different selections can give different
  source meanings.
- `linkSources_separated`, `linkFiles_separated`, `Prepared.start_separated`
  and `linkAfter_separated` need success of the corresponding call. Use
  `Build.undefinedSource` for the source specification and
  `Build.noImplementation` to exclude both constants and numeric families
  at its key, including earlier worlds.
- `Linked.structural` needs a specification job with the structural
  publication in `Basic_classes`. It recovers the source profile and
  the equality law at every pointed type assignment in the final world.
  Use `Op.Realized.shallow` for an export resolving to the canonical key.
- `Linked.external` needs a specification job with the symbol's publication
  and canonical key. `Linked.number` needs a specification job and a
  successful number catalogue lookup. The catalogue keys are provably
  disjoint from the scalar, Boolean and list constructor keys.
  `Linked.word` uses a specification job and an enabled word lookup.
  `Linked.collection` uses a specification job and the operation's
  canonical key. It identifies the checked source profile, supplied value
  and dictionary-application equation in the extended world.
  `Linked.numeric` needs a plain binding job publishing a family. It
  recovers either an ordinary or a dictionary-passing body realization.
  `Linked.qualifiedNumeric` selects the second if the binding has the
  supplied right-hand side and its preceding specification has class
  predicates. Use `Numeric.Adapter.Constrained.Body.eval` with the
  recovered realization and `Applies.denotes` with an explicit
  import's `applies` proof. These conclusions concern the final runtime
  at all admitted sizes. `Linked.datatypes` needs a source occurrence
  outside the three opaque scalar declarations in Num and the opaque
  Machine_word heads recognized by the selected profile. The result gives
  the allocation and constructor equations in the final runtime.
- `Linked.printer` recovers the concrete catalogue rule at the preceding
  frame and an extension to the final world for every foreign term site.
  For example, `Library.Lists.Records.repAt` preserves the symbolic
  interpretation and `Library.Numbers.Sites.Records.body_after` preserves
  the original checked body. `Library.Collections.Declaration.printer_preserves`
  recovers the canonical subject, the checked template and the unchanged frame.
- `Linked.replacement` needs a defined term-representation job outside
  `linked.foreignSites`. It yields the lowered right-hand side and the
  canonical symbol equation at every type assignment.
- `Linked.inlineBinding` needs an installed `let inline` job,
  `OrdinaryInline` at that job and a binding outside the unrestricted
  bare-reference form. An explicit target list always meets the last
  condition. The result is `Directives.Linker.Realized` in the final
  world. It gives the template, the typed lowering of its body and the
  equation for the canonical symbol. Use `Denotes.instances` for open
  applications at arbitrary type arguments. The [regression][tests]
  recovers this evidence for Isabelle’s `List.null` in a continued link.
- `Linked.inlineDefault` takes an unrestricted bare-reference job.
  `OrdinaryInline` excludes the dedicated Bool policy, class metadata and
  local class replacements at that job and at the selected sibling job,
  if one exists. The result gives the original checked equation or
  `Fallback.Discharged`. The latter identifies the source file, module
  block, both spans, the override job and its typed equation at the full
  promised scheme in the final runtime. For a lookup by canonical key,
  import [`Directives.Linker.Fallback.Standard`][fallback] and call
  `Directives.Linker.Fallback.certificate? linked key`. A successful
  lookup provides these facts for the default it found.
- An active relation occurrence suffices for `Linked.relations`. For
  recursive groups, classes and instances apply the corresponding
  `declaredIn` theorem with the supplied `Prepared.governs…` proof.
  `Prepared.patternOrigin` recovers first-match evidence and child lowerings
  for nodes satisfying `needsStep`. Use `Prepared.governsSugar` with
  `Sugar.Adapter.origin_of_governed` on extension-only collection forms.

An arbitrary union need not give a rule exclusive ownership of a node.
For other overlapping constructs use the actual component judgment or prove
the ownership premise of the component theorem. The target statements use
semantic models whose reduct satisfies the linked contract. They certify
neither external kernel executions nor agreement with an upstream printer.

## Reproduce the checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Standard +Silmaril.Logic.Lem.Standard.Tests +Silmaril.Logic.Lem.Standard.Examples.Thms'
```

The [mixed regressions][tests] exercise both targets, fresh and incremental
linking, admission failures, shadowing, dictionaries and typed replacements.
At [Lem 3802cb0][pin], the original Bool, Debug and Assert_extra roots link.
Bool supplies 22 true observations. Both targets stop in Basic_classes at
[structural equality][structural] with the executable default.
With the [certified predicate supply][supply], the unchanged Basic_classes,
Function, Tuple, Maybe and Maybe_extra closures also link on both selections.
Basic_classes retains the five [unavailable defaults][undefined] and
`pairEqualBy` as type-only names. Its 31 claims include the 22 from Bool.
Maybe and Maybe_extra each retain 54 claims, including their dependencies.
This replay counts claims without evaluating them.

With both predicates and reals, the [recursion adapter][nat-match]
checks Num's polymorphic [`gen_pow_aux`][power]. At client revision
`5cc5d9af1b`, both selections stopped at [`rationalPowInteger`][signed-power]
in the unchanged Num and List closures. To check the supported Num
declarations, set `LEM` to the pinned checkout and run the
[numeric replay][num-check].

```sh
python3 tests/lem/library/numbers/replay.py "$LEM" lean --powers gen_pow_aux
```

This command omits the signed rational and real powers and their
dependent declarations. It checks 1,400 of 1,428 Num declarations,
including 359 of 367 assertion sites on each selection. See the
[library guide](lem.md) for the pinned compiler audit and its policy.

[api]: ../../../Silmaril/Logic/Lem/Standard.lean
[client]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[carriers]: ../../../Silmaril/Logic/Lem/Standard/Carriers.lean
[dispatch]: ../../../Silmaril/Logic/Lem/Standard/Dispatch.lean
[views]: ../../../Silmaril/Logic/Lem/Standard/Views.lean
[example]: ../../../Silmaril/Logic/Lem/Standard/Examples/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Standard/Tests.lean
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[undefined]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L173-L174
[structural]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55
[fields]: ../../../Silmaril/Logic/Lem/Library/Numbers/Fields/Defs.lean
[supply]: ../../../tests/lem/library/numbers/Logical.lean
[power]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L366-L375
[signed-power]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1505-L1509
[nat-match]: lem-recursion.md#literal-and-offset-matches-on-a-polymorphic-functions-nat-argument
[num-check]: ../../../tests/lem/library/numbers/Link.lean
[fallback]: ../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Standard.lean
