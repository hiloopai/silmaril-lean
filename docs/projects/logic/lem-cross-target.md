# Checking both Lem prover selections

A Lem name can have one type and two different meanings. Use
[`CrossTarget.linkSources`][defs] to check one original batch with both the
HOL4 and Isabelle/HOL selections. Use `Standard.Linked.named_targets` when
the question is how **one** selection translates into both prover rooms.
[Standard][standard] remains the parser and linker for both uses.

## What §6.2.2 requires

The [manual][manual] asks for a preceding `val` and a definition for each
backend **on which the name is used**. HTML and LaTeX can display source
without such an implementation. In the [pinned typechecker][specs] the
error for a fresh target-specific name lacking a `val` is commented out.
Subsequent bodies are checked against the existing type, class constraints
and length constraints. The implementation [extends the same constant][extend]
by taking the union of its target sets. There is no equality check on the
ordinary right-hand sides.

Two different sets matter.

- **Overlap** uses the declared targets, including unrequested backends.
  A later ordinary definition must add new targets. An inline can refine
  an ordinary definition. An unrestricted inline is overridable, while
  a target-specific inline [locks its slots][lock]. A function
  representation [adds its backend to the constant's target set][add]
  and can also lock the slot.
- **Availability** uses the [effective backends][effective] of the current
  declaration. A [use][use] checks the difference between that set and
  the constant's targets *so far*. A later body cannot repair an earlier
  use. Even when the effective set is empty, Lem [checks the declaration][walk].

The implicit set and its complements exclude the explicit Lem translation
target. Rename lists, ASCII spellings and typesetting have distinct
[directive rules](lem-directives.md). A printer label alone gives no new
source binding.

An [empty representation][undefined] locks a slot without providing
an implementation. Pinned Lem can typecheck a reference to that name
and [fail during emission][emit]. For example, a `val f : bool` with
an Isabelle-only body and `declare hol target_rep function f = ;;`
can appear in an Isabelle-only assertion. An assertion for both
provers fails on HOL4. The [unavailable-name policy][absent] keeps
the typed signature and aliases separate from both runtime tables.

## Run a joint check

```lean
module
import Silmaril.Logic.Lem.CrossTarget.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Defs

open Silmaril.Logic.Lem.CrossTarget

def files := [("branch.lem", "
  val flag : bool
  let {hol} flag = true
  let ~{hol} flag = false
  assert probe : flag")]

#guard match linkSources files true with
  | .error _ => false
  | .ok d =>
    (d.require ["Branch", "flag"]).isOk &&
    observations d.hol == [(["Branch", "probe"], true)] &&
    observations d.isa == [(["Branch", "probe"], false)]
```

Pass `true` to require a preceding specification for every tagged ordinary
binding. The default permits inferred signatures as in the pinned checker.
Pass `(profile := Standard.mathematical)` for full predicates, reals,
unique description and mathematical collection operations. A custom
`profile` receives the target. A third positional argument such as
`some Standard.fullPredicates` overrides predicates on both sides.
Linking a quantified claim does not prove it or compute its truth.
Supply the whole import closure as filename/text pairs. To reuse two
prepared or resumed developments of that same batch, call `compare h i`.
Linker diagnostics retain their target and source span. Joint errors identify
overlap, unexamined ordinary bodies, incompatible profiles, ambiguous tuple
arities or inconsistent scopes. `d.require` additionally demands that a
specific public spelling be available on both selections.

`compare_iff` proves that the comparison accepts exactly the pairs
satisfying `Consistent`. `compare_manual` identifies its one extra
condition in manual mode. `linkSources_iff` shows that if a consistent
pair came from the two Standard runs, the combined run returns that
pair unchanged. These are equivalences for the stated policy. Lem and
Standard can still differ in what they accept.

### Simultaneous pattern bindings

For `let Wrap first second = Wrap right left`, the parser reads a
function head. If the imported `Wrap` is a constructor, the original
installation instead binds `second` and `first` in nearest-first order.
[Spine.jointInventory][pattern-sites] uses the two frozen namespaces
and publications. Every binder enters the existing overlap, preceding
specification, signature and alias checks. A wildcard with no binders
still requires both installations. A missing job, mismatched name list
or ambiguous location fails.

[Spine.SelectionChecks.destructured][pattern-pair] applies at an
original plain declaration with a non-simple lhs or a pattern job
on either selection. It recovers jobs for the **same original AST**
on both sides, their `Installed` laws, exactly the scoped binder names,
and the canonical rows. `BinderTypes` requires equal installed profiles
and, for ambiguous products, equal inferred keys at the actual scheme.
`Spine.Named` identifies the remaining sites for `Linked.covered`
and `Linked.aligned`. The single-key `Linked.publication` similarly
requires a non-pattern lhs.

Standard still checks linearity, totality and the original initializer.
For the source value of each projection, use the
[whole-file pattern reader](lem-patterns.md#simultaneous-pattern-declarations-in-a-whole-file).
Use the [field reader](lem-field-directives.md) for the distinct
obligations on field replacements. Joint naming and typing alone
do not compare the values of different initializers or interpret
backend quotations.

Run `python3 -B tests/lem/paired_source.py` for the
[original examples][pattern-tests]. Stock Lem checks the same files
with no target, HOL4, Isabelle and both together. Input-only mode
(`-i` per file) avoids printer restrictions. Stock accepts the partial
constructor pattern with warnings suppressed. Standard requires a
total match and declines it. Both reject the swapped flat and nested
products, repeated binder and unavailable initializer names.

[pattern-sites]: ../../../Silmaril/Logic/Lem/CrossTarget/Patterns/Defs.lean
[pattern-pair]: ../../../Silmaril/Logic/Lem/CrossTarget/Patterns/Thms.lean
[pattern-tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Patterns/Tests.lean

### When both selections link but comparison fails

For a combined adapter, construct a [`Spine.ofCombined`][spine]
from the preparation, the embedding of Standard into the combined
policy, the actual hooks and the returned `SourceDevelopmentWith`.
Use `Spine.standard` for an ordinary Standard result. The two
inputs must index the same original sources. Each component reads its
own typed log. `Spine.target_eq` identifies the selected target.

`Spine.checkSelections` is the common check of declarations,
qualifications, implementations and scopes. Its return type includes
these requirements. `Spine.checkSelections_ok` gives the converse
when its supplied coverage procedure succeeds. The selection checks
alone leave excluded ordinary bodies open. `Spine.checkFinal`
separately rechecks a named installation at both final instance
tables, with the same denotation guarantee as the Standard API.

[spine]: ../../../Silmaril/Logic/Lem/CrossTarget/Spine.lean

Call `inspectCoverage h i manual` on the two original Standard results.
In place of stopping at the first excluded ordinary body that cannot
be rechecked, it collects every such declaration in source order.
It still rejects conflicting names, definitions, signatures, availability
and scopes. An `.ok r` contains the located declarations in `r.val`
and evidence of all the other requirements in `r.property.2`.
Use `coverageGaps h i` directly to inspect the excluded bodies even
if another requirement fails.

`coverage_gap` proves that every reported occurrence is in the
original source and inactive on both selections. `inspection_strict`
characterizes strict comparison by successful inspection and zero
gaps. `linkSources_inspected` gives the same equivalence for the
original batch, given both Standard link equations. An inspection
with gaps supplies no joint link and no typing evidence for the
reported bodies.

For example, the [Machine_word release profile](lem-words.md) enables
all 312 widths. Both selections link the original nine imports and
Machine_word with 50 and 51 root assertions respectively. Only
Isabelle selects `size_test` among the two provers. Standard joint comparison
declines [`wordFromNatural`][word-alt] at line 1361. The OCaml body
uses a type-only injection and the `Size` class. A HOL printer and an
Isabelle inline occur between the `val` and that body. Six other
OCaml alternatives also lack an adjacent live specification.
The [independent word theorem][word-independent] still compares
installed catalogue operations under its width condition.
Pass `--release-widths` to the [joint library replay][corpus] to
repeat this inspection with the unchanged closure. Its `releaseWidths`
entry lists both selections' root labels and the seven gaps with
source locations. The [driver][word-inspection] obtains carrier
equality independently via `linked_types_eq`. It uses
`linkSources_inspected` to identify the strict outcome with that of
the release profile without linking either selection twice. The
supplement leaves the default profile's diagnostics and counts intact.

### Private typing of nonadjacent OCaml definitions

Import [CrossTarget.Private.Thms][private-body]. Given two independent
spines on the same original sources, run `Spine.checkStrict h i`.
It checks all the selection requirements, including the preceding
specification rule by default, plus equality of the ordered final
factory keys and profiles. Both tables must load at the declared
schemes. `Spine.Strict.excluded` recovers the
original RHS and evidence from one of three checks.

1. The adjacent plain check above uses the world before the `val`.
2. For an OCaml-only ordinary binding, the [private checker][private-check]
   can start in the world immediately after an installation. It
   reconstructs the original reservations across inactive, jobless
   siblings. `Private.Body.atSource` recovers the exact declaration
   and a continuation of its layout. `preceded` locates the installed
   `val` in the preceding part of that block. Ambiguous spans fail.
3. If **neither** prover installs the name, the
   [unused definition check](#unused-ocaml-only-names) works in both
   original scopes without adding any symbols.

In the second case the checker reads the ordered constraints in the
specification's own class environment. The qualified type must agree
between selections and lower to the actual scheme both at the body
and in each final world. The two body scopes must agree on resolution
and on the ordered preceding instance table. The original RHS supplies
a mixed class declaration premise in each private world, using just
the declared dictionary locals and the preceding policy and hooks.
This supports the phantom parameter of `size` and overloaded zero.

`view_hidden` excludes a nonrecursive subject from ordinary lookup.
`view_fresh` identifies every additional symbol with a typed,
previously unavailable local specification. `foreignPreceded` locates
that specification and its adjacent OCaml printer before the body.
Foreign names must consist of nonempty identifier components. The
private frame has pointed carriers for typing only. Neither selection
executes the body or exports the private symbol. No OCaml compiler,
printer denotation or equality of alternative bodies is assumed.

The seven Machine_word alternatives above pass this check. The
[regression][private-tests] also checks that late or absent factories,
a missing printer, a later injection, an incorrect argument and a
self-reference fail. It retains the independent rejection by
`compare` and the final-instance failure for the hidden supplier.
Use `Spine.checkFinal` for a particular selected definition even when
both ordered factory lists match. Excluded recursive groups, ambiguous
result grouping and arbitrary intervening layout actions remain
outside private coverage.

`Spine.Strict.factories` gives a common [factory table][final-proof]
for the final selections. `Private.Pair.factories` gives one for the
two preceding tables at a nonadjacent excluded body.
`Spine.OtherPair.factories` does the same for an adjacent plain body.
Each entry carries the same key and two typed lookups. Supply their
`Classes.Adapter.Installed` proofs and a fixed class goal.
`Factories.Table.derivable_iff` compares finite Horn derivability.
`exists_selected_iff` compares existence of an ordered resolution.
`selected_iff` characterizes both selected trees as projections of
one tree of named factories. The proof lifts priority across
renaming, including the failure of earlier candidates and every
recursive prerequisite. This is a statement about `Classes.Selected`.
It leaves search budgets, dictionary values and changes between a
preceding table and a later final table separate.

`Private.visible_factories` identifies the table with **all** factory
registrations in the class component at the installation, in order.
`view_inventory` proves that hiding the subject and adding private
symbols preserves this component. `Private.Pair.preceding` and
`Spine.OtherPair.preceding` give equality of the registration lists. Inline and replacement checks read the
same inventory through `Directives.Inactive.Site.info`. Ordinary
names still resolve only in the source namespace. See the
[pinned driver](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L413-L437).

In the [kernel regression][private-tests], a small Num client imports
only Base. Base and Right each define an instance of Flag for bool.
Two independent links check the same original files in different
legal orders. Both final factory lists are Right followed by Base.

| Order after Base | Factories at Num | Selected control | Final replay of chosen |
| --- | --- | --- | --- |
| Right, Num | Right, Base | false | Confirmed |
| Num, Right | Base | true | Declined |

Each link types four excluded sites. The OCaml body of `natPow`
immediately follows its plain specification and uses `flag true`.
The other three sites are a nonadjacent OCaml definition, a Coq
inline and a Coq replacement. The schemes, lexical scopes and lists
filtered by imports match at every site. Comparing only schemes
at the adjacent site or only imported registrations at the other
three would falsely accept these pairs.

Comparing all preceding registrations rejects each pair.
The exported module order also differs, so the full strict check
would already reject the two schedules on public scope. On either
common schedule strict checking succeeds. When Right comes last,
final replay of `chosen` fails on **both** selections. The absence
of a site mismatch on a common schedule does not certify agreement
with the final environment.

The [differential runner][replay] passes the same inputs to the pin.
It emits false for `chosen` and `other` in both prover targets
and both orders, using the final environment. Only the selected
`other true` is observed by the kernel test.

[private-body]: ../../../Silmaril/Logic/Lem/CrossTarget/Private/Thms.lean
[private-check]: ../../../Silmaril/Logic/Lem/CrossTarget/Private/Check.lean
[private-tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Private/Tests.lean

[word-alt]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1354-L1369
[word-independent]: ../../../Silmaril/Logic/Lem/Library/Word/Agreement/Thms.lean
[word-inspection]: ../../../tests/lem/CrossWidths.lean

## Guarantees on success

The [proof API][thms] separates four questions.

| Question | Evidence |
| --- | --- |
| Which source was checked? | `runs` recovers the two Standard successes on the unchanged batch. `inputs_eq` identifies their parses. `declarations_iff` identifies the lexical walk with `InSources`. Both chains retain their own typed jobs and dependency orders. |
| Which definition has this name? | `specAlias`, `jobAlias` and `publication` identify canonical owners from source specifications and actual publications. `Audit.exclusive` gives unique active ordinary keys for **every** target. A recursive group counts once per function. `covered` gives a selected target or two typed rechecks for each named plain let. `SelectionChecks.destructured` recovers each simultaneous publication. |
| What does a shared spelling resolve to? | `resolves_iff` and `symbols_eq` apply to the public scopes and pairs of jobs at the same file and offsets. `claimed` recovers both occurrences of a selected claim with its body, label, kind and matching frozen scopes. `installed_iff` characterizes adapter-only installations by source occurrence and activity. `inactive_iff` characterizes the declarations inactive on both targets. |
| Do the types agree? | `aligned` gives the same installed profile for selected plain alternatives of one owner. `definitions` recovers both lowerings and denotations for ordinary definition jobs. `require_iff` characterizes successful joint lookup exactly. `shallow` returns existing typed shallow values. `Shared.family` retains both arities, the full symbolic body and all ranges. |

### Bodies excluded by both selections

In the pinned Num file, [natPow][natPow] and [intPow][intPow] have
a plain OCaml definition immediately after the specification. Both
provers use target representations. Standard installs a primitive at
the specification and does not need the OCaml body to implement it.
The joint check still requires that body to be well typed.

For an ordinary let with a live adjacent specification, the [paired check][other]
examines the actual specification jobs in both links. The name must be
fresh, the specification must publish the primary and both final
implementations must have its plain scheme. The check lowers the RHS,
including parameters and annotations, in the world and visible namespace
immediately **before** that specification. `Spine.OtherPair`
requires equal schemes, matching name resolution and identical
ordered factory keys and profiles. Both tables must load at the
preceding world. A call at a concrete type can depend on an
instance even if the specification has no class constraint.
Neither development installs the excluded alternative.

For an excluded named binding, `Linked.rechecked` gives a successful
`otherPair?` or a successful `Unused.checkPair`. Only the first is
possible when the name has an implementation. It returns the two
terms with their lowering derivations. `OtherBody.next` recovers the exact next declaration in
the same lexical block from the original installation and a unique
source span. `OtherBody.stable` proves that mapping the term to the
final world preserves its interpretation at every type assignment.

On either selection, [`OtherBody.power?`][powers] checks for the
original numerical adapter's single-value publication at the canonical
key. Its evidence identifies the installed function on the designated
carriers as `Nat.pow` or `Int.pow` at every input. The proof reuses
`Standard.Linked.number` and computes the catalogue lookup. It needs
no assumption about the excluded term's meaning.

The [kernel example][tests] substitutes `let {ocaml} natPow x n = x`.
For inputs 2 and 3 the rechecked term returns 2 and each prover
implementation returns 8. Both accept the same specification. A Boolean
result or forward reference fails both the joint check and pinned Lem.
Pinned Lem accepts a self-reference in this excluded declaration because
its effective target set is empty. The pre-installation recheck declines it.
Acceptance here does not check OCaml emission, termination or agreement
with either foreign implementation.

[natPow]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L383-L388
[intPow]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L712-L716
[other]: ../../../Silmaril/Logic/Lem/CrossTarget/Alternatives/Check.lean
[powers]: ../../../Silmaril/Logic/Lem/CrossTarget/Alternatives/Thms.lean

### Unused OCaml-only names

```lem
let (left,right) = (true,false)
val spare [`hidden`] : bool -> bool
let {ocaml} spare x = if x then left else right
assert selected : left
```

Neither prover installs `spare`. The two names in the initializer
already have definitions when the body is checked. Both selections
observe `selected` as true, and joint lookup of `hidden` fails.
An active use through either spelling would fail to link. With no
requested target, stock Lem can typecheck that use. With either
prover requested, it requires the corresponding implementation.

[Unused.checkPair][unused] checks an ordinary `let {ocaml}` with a
vacant canonical key in both selections. It locates the declaration
using the [original job sequence][locate]. A preceding local plain
type-only `val` supplies its scheme and grouping from the declaration
scope. At a fresh name with no signature, the checker uses the same
ordinary inference and admission rules as a selected definition.
The two terms must have the same scheme and source grouping. Their
lexical scopes and ordered, loadable instance tables must agree.
No foreign symbol, model or default value is supplied.

[SelectionChecks.unused][unused-api] ensures that even the signature
inspection of a body with two absent profiles needs a successful
`Unused.atRow?`. The witness includes the exact occurrence and canonical
key. `Pair.atSource` recovers the written binding at both cursors from
source membership. `Body.unavailable` rules out final ordinary and
numeric lookup. `Body.stable` transports each term separately along
its own link. These are typing and within-selection guarantees.

Both `compare` and `Spine.checkStrict` use this check. To admit a fresh
unsigned tagged definition, pass `manual := false`. This is the default
for `compare` only. The [regression][unused-tests] includes the original
`let {ocaml} x : bool = []` from the [surface guide](lem-surface.md#following-a-parsed-declaration).
Standard skips it on both selections. Both paired checks and stock Lem
reject it. The [runner][source-replay] also covers a later reference,
overlapping definitions, a nested module, grouping conflicts and a
use active on Isabelle alone.

The new path handles plain schemes and terms checkable with preceding
selected symbols. Stock with an empty effective target set can also
accept a reference to a type-only subject or another unavailable
definition. This path declines both. It does not infer new dictionary
or length parameters, link OCaml, or compare runtime results across
provers. The locator may decline a walk that has to return from a
nested module.

[unused]: ../../../Silmaril/Logic/Lem/CrossTarget/Unused/Defs.lean
[unused-api]: ../../../Silmaril/Logic/Lem/CrossTarget/Unused/Thms.lean
[unused-tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Unused/Tests.lean
[locate]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Site.lean
[source-replay]: ../../../tests/lem/paired_source.py

### Class requirements

Lem checks that a later body’s constraints are a [subset][subset] of
the established prefix. It compares each class path and constrained
type variable. Suppose the methods `first` of `A` and `second` of `B`
each have type `'a -> bool`. The inferred definition `let {hol} foo x = first x`
cannot be extended by `let {isabelle} foo x = second x`. The dictionary
types can be identical. Both separate Standard links succeed. The joint
check rejects the change of class at the second definition.

The [qualification check][qualification] reads the typed class and
numeric logs. `classQualification_iff` and `numericQualification_iff`
identify the exact entries. For any canonical key with two known
signatures, `Linked.retained` proves that both logs record the same
qualifications and that each lowers to both signatures.
`Linked.sharedQualifications` gives equal lookup through any successful
`require`. A concrete call that adds no dictionary parameter can still
be paired with an ordinary definition. When a qualification is present,
the tuple check uses its plain type. The nested products representing
a multi-method dictionary do not contribute source tuple arities.

A shared `val foo : forall 'a. B 'a, A 'a => 'a -> bool` lets the
alternatives use different subsets. The [positive case][tests] checks
both implementations, an ASCII alias and different Boolean answers.
Without a `val`, pinned Lem can also inherit the first branch's
constraints in a body such as `let {isabelle} foo x = true`. Standard
infers the branches independently. The joint policy rejects mismatched
prefixes in that case. Declare a common `val` to fix their order.

### Tuple arity

At an ordinary signed key the [grouping check][grouping] can distinguish
source types with identical Core carriers. For example, both branches
below retain a list of triples.

```lem
val flags : list (bool * bool * bool)
let {hol} flags = [(true, true, true)]
let {isabelle} flags = [(true, false, true)]
```

Writing `(true, (false, true))` in the last line gives an arity error.
Using pairs of pairs in *both* bodies and writing
`list (bool * (bool * bool))` in the specification also works.

When the selection differs and the common plain type is ambiguous,
`Linked.grouped` recovers two signed jobs at the same canonical key
and a single binding with their scheme and source grouping. Each job
retains that binding in its frozen namespace. The
[expression reader][group-reader] verifies each original right-hand
side without a grouping hint. The [kernel example][tests] checks the
joint link and recovers three immediate components in the list element.

### Unavailable names and representations

Two checks apply even without a runtime implementation.

- `Linked.representation` records an unqualified function representation
  at the primary lexical key. `Audit.locked` excludes a later ordinary
  body, inline or such representation at that slot, for **any** target.
  An OCaml-only empty representation through an ASCII alias, for example,
  excludes a later `let {hol;ocaml}` through the primary. A `let {hol}`
  can still supply the HOL4 implementation.
- [`checkAvailability`][availability] checks all registered type-only
  signatures, including hidden names and re-exports. `declared_iff`
  distinguishes a live constant from a type-only entry. Apply
  `Availability.undefined` to `d.consistent.availability` or its
  `swap` to recover the original checked `val`, resolution at the
  directive, absence of a constant and numeric family throughout that
  chain, and the same lowered scheme on the other selection.
  `Linked.refuse` rules out joint runtime lookup through **every**
  public spelling of such a key.

[Source identities][identity] come from the declaring module, including
enclosing modules. Opens and includes can shadow a public name without
changing an earlier definition's owner. A `val` ASCII name or forward
alias can discharge its primary. An inline through that alias can conflict
with a later ordinary definition through the primary even on OCaml alone.
[Scope comparison][scope] respects leftmost value lookup and module
prefixes. It checks type heads, type bindings and constructor tags. It
allows different printer metadata and different scopes at different jobs.

## When meanings agree

[`Examples.flag`, `different` and `stable`][example] replay the named file
in the kernel. The checked Boolean flag at the same key denotes true on
HOL4 and false on Isabelle/HOL. The first assertion therefore has different
validity in the two pinned rooms. A second assertion, `if flag then true
else true`, holds in both. `Linked.named` transfers each observation
through the institution of its **own** selection.

For a common fragment, give scheme-preserving maps into the two final
worlds, a shared carrier interpretation, and pointwise equality on the
mapped primitives at every type assignment. `dependencies`, `toHOL` and
`toIsa` build such maps from a chosen set of canonical typed keys.
`eval_agree` handles arbitrary terms and environments. `saved_agree` and
`run_agree` require the two saved bodies or claim terms to be images of
one typed term. Equal source text alone cannot supply that fact.

Use `checked_agree` if each lowered body passes
[`compareBodiesWith`][verifier] against its image of the common term.
This allows one beta pass on each side, and checks typed global
references with [each world's own comparator][symbols]. The conclusion
is equality at every type assignment. `run_checked` specializes this
to two actual claims and takes `Pattern.Includes` from a single model
into the two designated runtimes. The inclusions supply agreement on
primitives. No agreement on the bodies' values is assumed.

[`Examples.checked`][example] verifies these two source assertions in
the kernel, with no hypotheses.

```lem
assert {hol} left : (fun x -> x) (if true then true else false)
assert {isabelle} right : if true then true else false
```

The common fragment is `Core.Data`. Its conditional has the designated
interpretation in both linked worlds. The labels differ because Lem
[reserves labels][labels] even on disjoint targets.

`Linked.entails_agree` proves an iff for arbitrary sets of translated
premises and a translated conclusion from the common fragment. The proof
identifies the two runtime reducts, uses the [inhabited pinned model
classes][development] and applies the existing model-expansive target
translations. Other symbols can differ. The result concerns translated
sentences in those rooms and does not identify the full prover institutions
or validate emitted scripts.

The common term and primitive agreements are **after elaboration**.
Even a shared `bool` profile tells us nothing about the dictionary
chosen inside a body. In the [tagged dispatch regression][tests],
the HOL4 body calls `tag (true, true, true)` and the Isabelle body
calls `tag (true, (true, true))`. The reference emits `T` and
`False`. With [source grouping for dictionary selection][dispatch],
the joint run gives `true` and `false`, also when a list instance
needs the element dictionary. Removing the triple instance makes
both versions of the flat call fail. Search on erased Core types
alone used to select the same factory for both. The comparison of
lowered terms cannot replace the source grouping checks or resolve
cases where the original shape cannot be determined.

### Checking dependencies by name

For a whole-batch result `ok : linkSources ss manual full? profile = .ok d`,
`d.typesEq? ok` returns a proof of equal carrier interpretations when
neither selection created relation witnesses. More generally,
`d.preparation ok layouts` and `d.types_eq ok layouts` take equality
of the two witness layout lists, including their designated points.
All three also require equal [word configurations](lem-words.md#selecting-widths-in-standard).
The default proof by reflexivity suffices for standard and mathematical profiles
and for an explicit shared configuration.
The proof shows that the datatype planner returns identical results
for fixed inputs and initial carriers on *any* two targets. It follows
nested modules and imports and proves that differences in the hint
for empty representations cannot affect allocation. Both the prepared
carriers and the optional Maybe codec agree.

For independent runs use `prepared_same left right layouts words` on
the two successful `Standard.prepare` equations for the same files.
For `Standard.linkSources` equations over identical source strings,
`linked_prepared_same` gives the same pair of conclusions and
`linked_types_eq` gives equality at the final worlds. Even the
predicate and real overrides can differ. These results require neither
joint acceptance nor agreement of the installed values. Resuming an
earlier batch can change the inputs to its initial allocation.

For ordinary definitions the [agreement checker][agree-check] can
establish the primitive agreements too. Give `d.agreement? types keys`
a proof that the two carrier interpretations coincide and a list of
canonical definition keys in dependency order. The [existing scheduling
checker][chains] starts from the intrinsic list and data operations.
For each key it resolves the HOL4 job's source body in its original
namespace. Rigid inference must determine one typed term over the
preceding keys. Both worlds must have an actual saved body at that
scheme matching the proposed tree. The Isabelle job can have different
source text and use different symbol allocations.

On success let `a` be the returned pair of a world and its agreement
proof. Reuse the proof for several observations.

- `a.property.value? x y` checks two shallow values against a shared
  canonical identity and scheme. It yields heterogeneous equality of
  their complete polymorphic functions.
- `a.property.claim? x y` checks both actual claim terms against the
  left source tree. It proves equality of the Boolean results without
  evaluating either one.
- `d.entails_on a.property` gives canonical name maps into the two
  worlds. Translated entailment agrees for **all** premise sets and
  conclusions over the returned fragment, using those same maps.

For independent lowerings of one located claim, [`Linked.claim_agrees`][agree-proof]
uses the checked scopes of the two jobs. `resolved_iff` transports
annotation-free resolution, including constructor exclusions on binders.
Each actual lowering must resolve in its own scope and rigid inference
must succeed in the agreeing fragment. For a different starting
fragment, supply its runtime agreement to `AgreesOn.extend`.

[`Examples.chain`][example] checks the following definitions. It proves
agreement of `twice` and of an assertion using it. The check declines
if `ident` is omitted. It also declines a separate flag with different
Boolean bodies in that same file.

```lem
val ident [`copy`] : forall 'a. 'a -> 'a
let {hol} ident x = x
let {isabelle} ident y = y
val twice : forall 'a. 'a -> 'a
let twice z = copy (ident z)
```

Failure is inconclusive. Pattern binders, opaque operations and
alternative terms with the same meaning can fall outside rigid
resolution or typed syntax comparison. This checks the installed
meanings. It does not validate a later backend rewrite.

### Comparing compound named statements

Import [CrossTarget.Compound.Check](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Check.lean).
Given a joint link `d` and equal final carrier tables `types`, build
a list of pairs of symbols with equal meanings at their **entire**
schemes. Start with `Compound.basis d types` for conditionals, pair
operations, lists and successor. Supply any needed Core natural
number literals as a list. Lem's overloaded numerals use a separate
[scalar payload](#using-installed-library-operations-in-a-compound-claim).

- `Compound.ofKey? a.property key` recovers a pair from the checked
  dependency chain above. `Pair.ofReduct` also accepts a common
  fragment with equal runtime reducts.
- Add [`Compound.variants d types`](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Variants.lean)
  for constructor calls and pattern matches on unsized datatypes.
- `Compound.checkFinal d types pairs name` runs `d.checkFinal`,
  compares the original class qualifications and checks agreement
  of both retranslated bodies using the preceding pairs. Add
  `result.pair` to the list. The result retains both local replays,
  the resolved public key and its two typed lookups.
- `Compound.named? d types pairs key` looks up the first named
  obligation on each selection, including polymorphic lemmas.
  `result.aligned.holds_iff` transfers truth or refutation.
  `Aligned.targets` identifies validity of the two actual translated
  statements in their designated linked institutions.
- Given an original claim selected on both sides and distinct
  obligation keys in each development, `Named.atSource` identifies
  both lookups with that claim's kind and located expression. The
  two frozen namespaces agree on resolution.
- `Named.entails premises conclusion V` transfers entailment from any
  indexed family of named comparisons to a named conclusion, in both
  directions. Each comparison can use its own pairs and expansion
  count. The family shares one joint link and one carrier equality.
  `V` is any HOL4 name supply.

The [proof](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Thms.lean)
maps both terms into a sum of their fragments. Only a certified
pair can move a left symbol into the right summand. The sum model
restricts to the original runtimes along both maps. The syntax check
includes type arguments, lambda domains and the **whole** context,
even unused locals. Agreement holds pointwise for every common type
and local assignment, including dictionaries. `term?` also accepts
non-Boolean terms. Both checks can recognize a pair of observed full
quantifiers. The optional `passes` argument unfolds saved definitions
using their runtime equations before the beta comparison.

The [kernel tests](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Tests.lean)
use a class method in two tagged definitions and transfer a compound
claim through its ASCII alias. Another claim branches on a flag with
different definitions. It holds on HOL4 and a constant-false dictionary
refutes it on Isabelle. A separate pair passes both local dictionary
replays but fails the cross-target body comparison.

The premise `forall v. if pick v then pick v else true` holds
for every dictionary. It does not entail `forall v. pick v`.
The test gives a counterexample on HOL4 and uses `Named.entails`
to refute the consequence on Isabelle. The proof uses the inhabited
designated source models and the entailment laws of both translations.
It does not assume class laws or restrict the shared local assignments.

For nominal data, `nominal` matches an operation at a specific size and
tag through the two inclusions of the datatype basis. The realization
proofs may differ. `constructors` handles a published constructor with
its own symbol. It uses both export laws at the same schema, member
and tag, then uses injectivity of uncurrying to identify the entire
functions. `variants` enumerates unnamed operations for regular unsized
groups. It adds public constructors for singleton top-level variant
declarations with a unique matching layout in each development.
The kernel regression takes the type and `ordering_match_2` from
[Basic_classes][basic]. The comparison succeeds with the nominal
pairs, fails without them and declines the same match applied to
`LT` instead of `EQ`.

The check is sufficient. It can decline opaque symbols, unlisted
dependencies or differently expressed equal functions. It compares
installed meanings. Local final-instance replay covers only the
requested declarations. It gives no guarantee for other rewrites or
output of a prover printer.

### Using installed library operations in a compound claim

Import [CrossTarget.Compound.Library.Thms][paired-library]. For two
successful Standard links `h` and `i`, a `Compound.Registered`
contains a pair and the exact world lookup of each symbol at the
canonical key. Use its `.val` in the list of pairs.

| Operation | Requirements |
| --- | --- |
| `Compound.number? h i carriers on key` | Equal prepared type tables and equal real-operation enablement. `number?_iff` characterizes success by [Num admission][num-admission], including both installation jobs. |
| `Compound.collection? d ok layouts op` | A joint mathematical link and equal witness layouts. `collection?_iff` identifies success with `d.uniformCollection op` below. |
| `Compound.structural? h i` | Both [structural equality lookups][structural] certify equality at every pointed type. |

`Compound.scalar h i carriers x` pairs the unnamed scalar operation
`x` embedded by the Standard expression adapter. For the payload of
an overloaded Lem numeral, use `.numeral n`. The claim also needs
agreement of the method that converts that payload. A registered
function and an anonymous primitive are different symbols. Each
occurrence must match its own pair.

Supply `(keep := keys)` to `term?`, `sentence?`, `named?` or
`Compound.checkFinal` to leave particular definitions intact while
expanding their callers. The default is the empty list. The name
hint can only suppress an expansion. It cannot justify a symbol
match, change a local replay or authorize an additional rewrite.

The [kernel tests][paired-library-tests] compare the original
[subset reflexivity lemma][set-refl] with reduced imports. A second
test unfolds an ordinary caller of `Num.natDiv`, retaining
`Num.natLess` at its registered symbol. Without the latter
restriction, the comparison reaches an unpaired anonymous primitive.
It also declines without the certified division pair. The quantified
claim asks whether `x / x < x` for every natural number. At one the
inequality is false. The kernel test proves agreement of the two
statements and leaves their validity open.

[paired-library]: ../../../Silmaril/Logic/Lem/CrossTarget/Compound/Library/Thms.lean
[paired-library-tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Compound/Library/Tests.lean
[structural]: ../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Standard.lean
[num-admission]: ../../../Silmaril/Logic/Lem/Library/Numbers/Agreement/Thms.lean
[set-refl]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L393-L418

### Mathematical collections

Import [CrossTarget.Collections.Thms][collections]. For a successful
mathematical joint link with equal witness layouts,
`d.uniformCollection o` checks that both developments installed the
same catalogue operation. It excludes HOL4's unspecified ordered-list
conversion and [Map.union][map-source], which prefers opposite sides
on the two targets. On the latter, [decoded results agree exactly when
the tables agree on their common domain][map-client].

`d.collection_binding` supplies a typed symbol in
`d.collectionFragment` for every admitted key. `d.collection_eq`
derives equality of the designated polymorphic functions, including all
dictionary arguments, from the two installation laws, common codec and
Standard's off-domain choices. `d.entails_collections` transfers
entailment in both directions for any premises and conclusion mapped
from this fragment. This result is about the designated interpretations.
It includes no agreement assumption on the exported functions and
does not certify foreign printers. The [kernel test][collections-test]
uses the pinned Relation closure block with reduced imports and a
re-export. It checks the reindexed symbol on both sides. The type-only
comparison variants cannot enter the fragment.

The [Set extrema][set-extrema] retain a class-qualified specification
and foreign printers on both selections. For a checked type-only
publication, `Availability.qualified` recovers the declaration, its
nonempty constraints and a scheme known to both selections. The scheme
compared here has the constraints removed. The collection adapter
[checks the original prefix][extrema-policy] separately. The test
keeps the locations of both `val`s and proves that `require` refuses
`findMin` and `findMax`. Neither is in the common callable fragment.

[set-extrema]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Extrema.lean
[extrema-policy]: ../../../Silmaril/Logic/Lem/Library/Collections/Unavailable/Thms.lean

## Checking a later choice of instances

The [pinned driver][final] gives the backend the final environment.
Its [method rewrite][rewrite] can use an instance a client never
imported. Consider `Client.answer = Base.flag true`. The instances
in Left and Right return true and false respectively.

| Order after Base | Client imports | Linked answer | Replayed answer and both emitted answers |
| --- | --- | --- | --- |
| Left, Client, Right | Left | true | false |
| Left, Right, Client | Left | false | false |
| Right, Left, Client | Left | true | true |
| Left, Right, Client | Left and Right | false | false |

[`Examples.hiddenInstance`][example] proves the first row's joint link,
both observations, both replay values and the failed comparison in the
kernel. The [differential runner][replay] separately inspects the emitted
HOL4 and Isabelle definitions with `-no_dep_reorder` in all four cases.
Both Standard selections check the same file order. Unimported
instances already registered at the call participate in its translation.

Call [`d.checkFinal name`][final-check] after joint linking to test a
particular public spelling. It resolves the primary and invokes the
existing class rechecker at the original job scope in each selection.
The instance inventory includes every factory from the final log,
in order, and keeps the final inline choices. For each selection
the check compares the resulting body against its own saved definition.
It allows different answers across selections. In the kernel proof
[`Examples.retainedInstance`][example], HOL4 uses a class method and
Isabelle returns false. Both checks succeed through the ASCII alias
of one constrained `val`. To inspect a replay
separately, use `replay d.hol key` or `replay d.isa key` at the
canonical key. A closed Boolean result has a `boolean?` observation.

[`Replay.denotes`][final-proof] identifies the selected source
declaration and proves that the replayed source term denotes exactly
the installed symbol's value for every assignment of types and
dictionary arguments. The evidence is the checked retranslation and
successful typed comparison. Apply `Build.install_site` to `r.job`
for the exact file and position in the lexical block.

This is an optional check of one body. A definition outside the class
adapter's retranslation fragment, a missing body or an opaque symbol
can prevent confirmation. Even a different factory with the same
result can fail the comparison. Transitive dependencies and instance
bodies keep their linked meanings. The check leaves the two original
developments intact and gives no end-to-end claim about emission.

For a changed factory, try [`Compound.expandedReplay? r passes keep`][expanded]
on the individual retranslation. Only saved definitions with checked
symbol identities and runtime equations can unfold. The keys in
`keep` remain opaque. The returned symbol has the original lookup
and the same value as the retranslation at its entire scheme.
`expanded_denotes` derives the same source denotation guarantee as
`Replay.denotes` from success of this separate check.
`Spine.Replay.sourceValue` identifies the admitted source of the
retranslation itself even when neither comparison succeeds.

The [supplier tests][changed-supplier] vary just the result of the
unimported Right instance. Both changes of supplier fail the original
syntax check. One expansion confirms preservation when both return
true. It refuses the first row of the table on both targets.
These equations hold in the designated linked runtime.

[expanded]: ../../../Silmaril/Logic/Lem/CrossTarget/Compound/Check.lean
[changed-supplier]: ../../../Silmaril/Logic/Lem/CrossTarget/Compound/Tests.lean

## Limits and checks

- The [inventory][inventory] covers named ordinary, recursive and inline
  lets in files and nested modules. [Simultaneous pattern bindings](#simultaneous-pattern-bindings)
  require matching scoped installations. The linker handles transformations, class members,
  relation groups and directives. The joint checker compares advertised
  canonical values and families from their jobs. It does not recheck every
  unselected declaration or every backend representation. The overlap
  check for function representations uses the local spelling and known
  aliases. It cannot follow a qualified path or an open to an imported
  constant on an inactive backend. Inspect
  `d.inactive` and each selection's `foreignSites` separately.
- For excluded ordinary definitions, Standard joint coverage uses the
  adjacent live check or the unused OCaml-only check. The live check
  declines recursive groups, intervening declarations, qualified
  signatures, length parameters and ambiguous tuples. An unselected inline may remain
  when the name has an installed profile, as with [`Bool.imp`][bool]. Use [`Spine.checkStrict`](lem-directives.md#inlines-excluded-from-a-link)
  for a paired lowering certificate of each inline skipped by both links.
  It also [checks excluded quotation-free function representations](lem-directives.md#function-representations-excluded-from-a-link).
  `Directives.Inactive.Replacement.outstanding` lists excluded foreign
  representations. A target-private binding without a `val` can be
  used privately. Standard may reject an undischarged `val` that the
  reference permits when unused. Standard also requires a checked equation
  for an inline replacement of an existing value.
- [Profile equality][signatures] compares lowered schemes and numerical
  families. The two typed logs supply the retained class constraints separately.
  These checks do not invert erasure.
  Right-nested products in plain types at shared, differently selected
  declarations require the paired evidence above. This can reject
  valid source, for example with unsigned bindings, class or numeric
  parameters, an adapter installation or an unsupported expression.
  One declaration selected by both targets does not trigger this check.
  Scope checks can be stricter than necessary for unused names.
  The pairwise scans are intended for development-sized batches.
- The vector example checks different numeric family bodies in Standard.
  The pinned compiler reports an unimplemented numerical-variable feature
  during emission for this example. It is a Lean regression only.

```sh
lake build --wfail +Silmaril.Logic.Lem.CrossTarget.Audits +Silmaril.Logic.Lem.CrossTarget.Tests +Silmaril.Logic.Lem.CrossTarget.Compound.Tests
python3 -B tests/lem/cross_target.py
```

The [differential runner][replay] builds the pinned compiler using the
[surface test prerequisites](lem-surface.md). Each case runs **one**
`-hol -isa` invocation. It checks the emitted flag definitions in the
ordinary and overloaded examples, the dictionary projections,
the four instance orders, the expected diagnostics and the original `library/bool.lem`
with all 22 true claims in each linked runtime. [Lean regressions][tests]
include cases where both single-target runs succeed and the joint check
fails. The proof audit permits only the repository's three standard axioms.

The runner also links the complete [Bool][bool], [Basic_classes][basic]
and [Function][function] batch in both modes. All 31 assertions return
true on both selections. The runner checks their labels against both
emissions, 28 qualified keys, six unavailable names and a shared chain
for `Function.id`, `comb`, `flip` and `curry`. It reuses the
[logical test supply][logical] for the full predicate interpretation.
These are executable checks. The runner does not prove equality of
the prepared carrier tables or the 31 propositions in the kernel.

For that three-file batch the runner passes [`-auxiliary_level auto`][auto]
to Lem. This [keeps the assertions][aux]. The default fails during
emission on the inline reference to `unsafe_structural_equality` at
line 77 of [Basic_classes][basic]. Neither prover runs here.

Pass `--kernel-bool` to additionally prove the joint link and the 22
true observations per selection from the exact pinned [Bool file][bool].
The runner quotes the UTF-8 source in a temporary Lean module, certifies
the parse and both links, matches a Whole tree on each side, checks
all six [Boolean installation
contracts](lem.md#library-contracts) and the observations by kernel
conversion, and audits the theorem's axioms. This step needs substantially more
memory than the ordinary replay. It leaves the repository unchanged.

### Strict comparison with the checkpoint supplements

```sh
python3 -B tests/lem/cross_library.py --supplements --compiled --jobs 4 --output /tmp/lem-supplied.json
```

The [joint driver][supplied-driver] checks each original library root
with its complete closure and then the union of the 29 accepted files.
The [checkpoint][checkpoint] supplies the corpus and single-target
compiler environments. For every root the driver checks that the
combined compiler invocation selects the same modules. It records the
source hash and both output hashes. The union is a separate Silmaril
link in filename order. [Transform][transform] fails on both selections
at the unbound `find_non_pure` on line 213 and is excluded from the union.

The checkpoint and joint driver share the [same supplements][supplied-setup].
Machine_word uses the 312 release widths. List_extra uses the certified
`unfoldr` interpretation with an empty list outside finite traces.
For HOL4 Set_extra the chosen arbitrary ordered conversion always
returns an empty list. Each side retains its own preparation,
adapter order and source link equation. Equal layout lists and equal
word configurations give equal carrier interpretations by
`prepared_same`. No claim or private body is evaluated.

All 29 pairs and their union pass `Spine.checkStrict` in manual mode.
The union has 542 ordered factories. Root inventories exclude imported
duplicates. Their selected labels, type-only names and excluded ordinary
definitions must match the union.

| Distinct names in the union | Shared | HOL4 only | Isabelle only |
| --- | ---: | ---: | ---: |
| Selected claims, including open lemmas | 1,286 | 3 | 1 |
| Type-only names | 33 | 0 | 4 |

The [binder check](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Check.lean)
compares every common claim in each full closure and the union.
Of the shared names, 118 are open. The HOL4-only `in_univ_thm`
is open too. Each side’s `openLabels` and `claimSites` must match
the root inventories. To check the joint results against a separate
single-target replay, use the same clean checkout for both commands.

```sh
python3 -B tests/lem/checkpoint.py --libraries --supplements --native --jobs 4 --out /tmp/single.json
python3 -B tests/lem/cross_library.py --supplements --compiled --jobs 4 --checkpoint /tmp/single.json --output /tmp/joint.json
```

The runner compares the pin, revision, hashes, imports, supplements
and job counts. For each positive root it restricts the union to
the root’s **entire** import closure and checks that the individual
ledger has the same claim keys, kinds, files, expression lines and
open or closed status. Transform must still fail at the original site.

`Compound.checkBinders` requires unique keys on each side and checks
parameter names, local names, type arity and each local’s type.
Missing counterparts are allowed for one-sided claims.
Given successful selection and binder checks, a source claim and
selection on both sides, [`MatchBinders.atSource`](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Thms.lean)
recovers both named obligations, the same source expression, kind,
lexical resolution and ordered names. Both matrices admit the same
typed context, including dictionary inputs and unused arguments.
The lemma applies to independently combined policies. It gives no
equation between the matrices. With equal carriers and a separate
`Compound.Aligned` proof, `Aligned.targetsOf` transfers empty-premise
entailment between their linked target institutions.
`Aligned.entailsOf` allows an arbitrary indexed family of premises
when each premise pair is also aligned.
The [dictionary test][changed-supplier] has matching inputs and
different validity. Duplicate keys and an open-to-closed mismatch fail.

The HOL4-only labels are [Set_extra.in_univ_0, in_univ_1 and
in_univ_thm][univ-only]. Isabelle alone selects Machine_word.size_test.
The additional Isabelle type-only names are Num_extra.integerDiv_t,
integerRem_f, integerRem_t and naturalOfString. Machine_word.ocaml_inject
remains unavailable on both sides.

`alternatives` contains two adjacent Num powers and seven privately
typed Machine_word bindings. Each private entry records the `val`
and body lines, the two preceding installations and the ordered
prerequisites. `Size` applies to parameter 0 for wordFromNatural and
wordFromInteger, to parameter 1 for zeroExtend and signExtend.
signedLess, signedLessEq and signedDivide have no explicit prerequisite.
The reduced wordFromNatural example in [Private.Tests][private-tests]
proves acceptance, the adjacent check's refusal and absence of the
injection from both linked worlds by kernel conversion.

`excludedInlines` records 35 inline occurrences with 32 distinct
spellings excluded on both sides. Relation.transitiveClosure,
Set.fromList and Set.sigma each have two such alternatives.
The checker also covers Machine_word.wordFromNumeral at line 1659.
This is separate from the seven ordinary Machine_word bodies.
[`Spine.Strict.excludedInline`](lem-directives.md#inlines-excluded-from-a-link)
provides private typing in both selections. The driver compares the
locations and spellings in the union with those in the root files.

`skippedReps` locates term representations for other backends by
enclosing module, subject path, target and line. All 16 quotation-free
replacement terms have paired typing evidence. There are four empty
representations. The 643 foreign representations remain uninterpreted
by this check. The separate [directive proofs](lem-directives.md#function-representations-excluded-from-a-link)
confirm the TeX identity for Relation.relFromSet and refute agreement
of 14 Coq Word projections with the prover operations. The Coq
Basic_classes.defaultCompare body creates no public prover symbol.

`finalChecks` requires separate retranslation of Basic_classes.pairGreater,
pairGreaterEq and Maybe.maybeEqual whenever their modules occur. Each
success certifies preservation in its own target by `Spine.Replay.denotes`.
Agreement of the selected labels alone establishes neither equality of
the propositions nor their truth.

`classReplays` goes through the class adapter's original `.definition`
notes. It records each side's successful method or first diagnostic
by canonical key. Of 184 distinct keys, both sides confirm 37, HOL4
alone confirms three and Isabelle alone confirms two. The remaining
142 have no confirmation in this check. The notes include primitive
specifications with no ordinary body, and some bodies use syntax
owned by another adapter. This inventory excludes claims, factory
bodies and ordinary jobs without a class definition note.

The only change of successful method between the individual roots
and their union is [`Set.bigunionMap`][bigunionmap]. In Set's own
closure, both bodies refer to the [default SetType instance][set-default].
In the union, retranslation selects [Set_extra's instance for
sets][set-instance] instead. Both targets omit the only method,
`setElemCompare`. The driver records the two actual lists of named
references. It requires the syntax check to decline in the union and
the expanded check to succeed while keeping Set.map and Set.bigunion
opaque. This certifies preservation **within** each target despite
the change of instance. The other 36 two-sided successes use the
original check directly.

[bigunionmap]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L535-L544
[set-default]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L263-L269
[set-instance]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L137-L139

### Inferred type and dictionary argument order

A name from inference need not correspond to the same slot in two
implementations. Lem [prepends fresh variables][fresh-vars], follows
their substitutions in that order and [names the remaining variables][leftover].
An unsigned definition receives [the enumerated parameter set][unsigned]
and [constraints ordered by path and type][ptset]. The emitter
[filters inlined classes][class-pats] before creating formal arguments
and [specializes the same list at calls][class-args]. Reversing every
inferred interface would give the wrong answer, for example on
`Basic_classes.tripleLess`.

At [`Map.map_setElemCompare`][mapcmp] the pin uses
`('d,'c)` for the first map, `('b,'a)` for the second and
`'e` for the result. The installed Lean interface numbers these
roles from zero in order of occurrence. Pinned constraints are
`SetType a,b,c,d` then `MapKeyType b,d`. The installed constraints
use indices `0,1,2,3` then `0,2`. The two permutations from
installed to external indices are therefore `[3,2,1,0,4]` and
`[3,2,1,0,5,4]`. All six dictionary carriers on HOL4 and Isabelle
are Boolean tails with no methods. Both printers omit the six
parameters. OCaml retains them and reads comparisons `d,c` for
the left map and `b,a` for the right.

Use [`Order.export?`][order-export] with the final class context,
public namespace, canonical key, external qualification and tuple key.
It returns the original installed symbol and an `Export.body` typed
at the external curried scheme. Already elaborated consumers keep
their original calling convention. This check is separate from the
strict comparison of two source selections. It never changes a
declared `val`, instance precedence or an inline override.

[`Order.infer?`][order-defs] uses rigid matching to propose a
parameter renaming. `check` verifies both inverse laws, substitution
through the entire type and a second bijection on class constraints.
The test includes the class path, methods and parameter, even at
empty dictionaries. `grouped?` also checks that the same renaming
preserves the source tuple key. The automatic matcher can decline
phantom parameters. An explicit candidate can use `check` and
must still justify the tuple key for a grouped interface.

[`Alignment.eval_wrapper`][order-thms] proves that for every model,
type assignment and vector of dictionaries the external body returns
the installed value at the permuted arguments. `eval_call` covers
open typed applications at arbitrary substitutions. `arguments` is
invertible even if the substitution identifies two parameter types.
`denotes` characterizes the original global by successful selected
evidence for precisely the external goals at the same instance table
and local assignments. None of these results assumes that two
dictionaries of the same type agree. The comparison concerns the
calling convention of one symbol. The meaning of a foreign method
on a different backend requires separate evidence.

The [regression][order-run] reads the pin's three printed environments
separately and parses each external profile **after** the original
sources are linked. It checks every selected unsigned ordinary,
recursive or inline value in its own import closure and in the union.
Explicit specifications and class methods, including later inline
replacements, already have declared interfaces. All 50 inferred keys
agree on the two supplemented selections after alignment.

| Change from installed to external order | Keys |
| --- | --- |
| None | 36 |
| Type parameters only | `Either.either_setElemCompare`, `List.mapiAux`, `Maybe.maybeCompare` |
| Type and dictionary arguments | `Map.map_setElemCompare`, `pairLess` and `pairLessEq`, and both greater comparisons on triples through sextuples |

The driver checks 23 non-inline qualified prefixes per printer,
the reversed tuple consumers and the Map instance. Three additional
qualified Set aliases are inline. The [kernel fixture][order-test]
also runs as emitted OCaml and distinguishes two dictionaries at the
same carrier. The large inventory is an executable observation.
`Transform` fails at `find_non_pure` on all three targets. Printed
profiles do not certify the backend kernels or OCaml implementations
of library primitives.

```sh
lake build --wfail +Silmaril.Logic.Lem.CrossTarget.Order.Tests
python3 -B tests/lem/inferred_order.py --output /tmp/order.json
```

[fresh-vars]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1404-L1417
[leftover]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1869-L1900
[unsigned]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2483-L2501
[ptset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L270-L281
[class-pats]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L463-L502
[class-args]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L875-L920
[mapcmp]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L319-L324
[order-export]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Export.lean
[order-defs]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Defs.lean
[order-thms]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Thms.lean
[order-test]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Tests.lean
[order-run]: ../../../tests/lem/inferred_order.py

### Preservation from the scheduled installation

Use [`Scheduled.origin?`][scheduled] on a spine and canonical key.
It walks the actual typed file chain. The result keeps the selected
job, preceding world and scope, checked installation and extension
from there to the final world. The job must publish a fresh value
and introduce the exact qualification retained in the final log.
It checks the full ordered constraint list and any inferred grouping.
[`Origin.value`][survival] proves that the final registered symbol
still implements the value at this cut, including for a supplied
primitive. `Site.policy` recovers the actual policy rule and any
lowered premises using the final runtime restricted to the two frames.

The [ordinary body check][scheduled-check] has two separate stages.

1. `Origin.check` checks the original RHS with the class adapter or
   the combined expression hooks **in the preceding world**. The
   installation retains the lowering judgments in propositions. To
   recover executable evidence of the class route, the check requires
   exact typed equality to the canonical saved expansion immediately
   after this job. It preserves the signed or inferred interface, local
   dictionary slots, and tuple grouping. `Original.survives` proves
   the final saved syntax is exactly the transport of this term.
   `Original.denotes` gives its meaning for all type and dictionary
   assignments. The direct case uses independent dictionary evaluation.
   The mixed case uses the lowered child under the original combined
   policy and yields `Classes.Adapter.Realizes` by `Original.realizes`.
2. `Original.update` repeats the check in a [restricted world][view].
   Earlier symbols, preferred bodies and numeric families keep their
   original identities. Only later registered factories can introduce
   keys. `Site.latest_eq` proves that the inventory changes only in
   its factory list, which becomes exactly the full final list.
   `Original.identical?` compares typed terms before beta reduction.
   `Original.compare?` also requires the same checking route and can
   optionally expand certified bodies. Success gives `Original.confirmed`
   at the updated table. Failure can be inconclusive.

[`Site.resolve_iff`][survival] explains exactly when a completed
search retains a previously selected tree. Before the first occurrence
of its supplier there must be no viable candidate in the extended
table, recursively at every prerequisite. A previously unusable older
candidate may now be viable. A local parameter cannot be displaced.
`Site.rebuild` proves that a previously selected goal still resolves
when the new search finishes. Dictionary construction succeeds exactly
when the environment supplies every parameter required by the *new*
tree. Missing slots do not trigger backtracking.
`selected_iff` needs no search budget, and `grouped` applies the
criterion before restoring the original factory arguments at the
written tuple arities. A changed tree alone says nothing about whether
the two implementations have different values.

`Site.retains_iff` extends the criterion to an entire typed body.
It inspects the specialized constraints of the global references
in that body. `Original.typedDenotes` recovers an admitted class
term and proves that, if no such use is shadowed, its transport
denotes exactly the installed value under the loaded final table.
This proof uses `Classes.Denotes.transport` and requires neither
a second name lookup nor a search depth. For a mixed body use
`Original.realizes` and the separate `Original.confirmed` check.

For paired ordinary bodies, `Original.aligned` derives a common
[`Factories.Table`][final-proof] from equal preceding factory keys
and profiles in order. Its `selected_iff` identifies the same
supplier and prerequisite tree for any common goal. Each completed
update also gives `Original.finalInstalled`, a load of the full
final table.

The supplemented driver records each key in `scheduled` twice,
in its defining module's closure and in the union of all 29 files.
All 184 qualifications and preceding ordered factory tables match
across targets.

| Kind of installation | HOL4 | Isabelle/HOL |
| --- | ---: | ---: |
| Ordinary, class adapter | 40 | 39 |
| Ordinary, combined expression hooks | 106 | 106 |
| Supplied at a `val` | 34 | 35 |
| Recursive ordered list fold | 2 | 2 |
| Recursive Set iteration | 2 | 2 |

All **144** keys with two ordinary bodies have matching plain groupings
and confirmed final-instance interpretations on both sides. Of the
107 additions to the narrower replay, 103 use combined hooks on both
sides. Four use them on just one side. `Basic_classes.defaultMin`,
`defaultMax` and `ordCompare` share their defining lines, while
[`Set_extra.toOrderedList`][toorderedlist] selects different source
bodies. There are 22 ambiguous product interfaces per target with an
explicit grouping.

The union requires one factory expansion for `Set.bigunionMap`. The
other paired bodies pass the exact syntax check within each target.
[Kernel examples][scheduled-tests] retain a
three-parameter grouped interface in dictionary order `[2,1,0]` and
observe a Boolean changing from true to false after an unimported
instance. The [Set example][set-test] applies `Site.shadowed_iff` to
the two loaded tables and proves value preservation with both Set
operations opaque. The new instance requires the local `SetType 'b`
dictionary. The old default has no prerequisites. The example
abbreviates imports and uses a constant auxiliary comparison in the
omitted method. The driver uses the original files intact.

Of the other 40 keys, 33 are supplied on both sides. HOL4 supplies
`Machine_word.wordFromNatural`, while Isabelle supplies `Map.delete`
and `Relation.relId`. The opposite selection passes the ordinary
check at each of those three keys. The 33 HOL4 and 37 Isabelle
protected unavailable keys are disjoint from all 184 installations.
`origin_unavailable` proves that a protected key yields no origin
on any separated development. A successful source link gives
separation by `Elaboration.linkSourcesWith_separated`.

[`Origin.recursive`][recursive-cut] recovers the original recursive
equations at the final reduct. It requires a singleton recursive job
under a policy governed by the recursion adapter. Standard and both
supplements preserve this governance for these jobs. A new class note
excludes the unrelated rules. A saved body selects the ordered fold
(`List.allDistinct`, `List.isPrefixOf`), and a primitive batch selects
iteration (`Set.leastFixedPoint`, `Set_extra.leastFixedPointUnbounded`).
This result includes the checked source arms and the existing target
equations. It does not assert termination of the unbounded iteration
or a fresh elaboration of recursive calls at the final table.

The corpus totals are executable observations. These tests distinguish
within-target preservation from cross-target semantic agreement. They
do not assume that independently supplied operations agree, run foreign
code, or validate the statements printed by the external prover backends.

[scheduled]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Defs.lean
[survival]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Thms.lean
[scheduled-check]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Check.lean
[view]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/View.lean
[recursive-cut]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Recursive.lean
[scheduled-tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Tests.lean
[set-test]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/SetTests.lean
[toorderedlist]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L106-L113

Examples where the mathematical functions can differ include
[conflicting Map.union inputs][map-client],
[negative integerSqrt](lem-numbers.md#integer-square-roots-on-all-inputs),
[arbitrary ordered enumeration](lem-collections.md#hol4-arbitrary-ordered-conversion)
and [word fields outside their agreement conditions](lem-words.md#exact-conditions-for-field-agreement).
Isabelle also selects a [wordToHex placeholder][hex].
The [selected word comparison](lem-words.md#comparing-the-original-selected-claims)
accounts for all 216 Word and 50 shared Machine_word labels in independent
imports. The comparison of unrestricted methods declines
`extract_concat_test` and `update_test`. A [check of the original
closed terms](lem-words.md#truth-of-the-closed-assertions) proves that
the two operands agree in each selection, at 1234 and 1106 respectively.
See also the separate [numerical](lem-numbers.md)
and [collection](lem-collections.md) proofs for their exact source batches.

[supplied-driver]: ../../../tests/lem/CrossSupplied.lean
[supplied-setup]: ../../../tests/lem/standard/Supplements.lean
[univ-only]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L74-L76
[hex]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1363-L1367

### Agreement of supplied and recursive class definitions

The [supplemented runner][supplied-driver] records `agreement`
separately from `scheduled`. Each positive key comes from a
`Compound.Registered` pair with both lookups and equality at the
whole lowered scheme. This is agreement across the two designated
Core interpretations, for all type and dictionary arguments. The
runner compares the keys obtained in each defining module with
those in the union. It runs no mathematical or foreign operation.

| Installation on both targets | Agreed keys | Basis |
| --- | ---: | --- |
| Collection specification | 27 | Common mathematical defaults and compatible result codecs |
| Machine word specification | 4 | Same selected widths for injections and casts |
| Ordered List fold | 2 | Saved terms and their reachable dependencies |
| Set iteration | 2 | Installed stopping tests and updates |

The [specification policy][spec-policy] allows Standard's rules
and collection rules that preserve every entry except ordered
enumeration. The HOL4 ordered import and the guarded `unfoldr`
supplement satisfy it. [The recovery theorems][supplied-agreement]
use actual publications at the selected keys and transport their
interpretations through subsequent jobs. The collection proof
compares both mathematical supplies at the whole dictionary prefix.
The word proof uses `Standard.Prepared.wordIn` for the two casts,
`wordFromBitlist` and `wordFromNumeral`. The List check uses
`Compound.savedPair?` with intrinsic symbols, recovered structural
equality and the existing [dependency traversal][pair-load]. No
assumption that arbitrary dictionaries implement structural equality
is needed.

Of the 40 keys without two ordinary bodies, this accounts for 35.
Two uniform comparisons are deliberately excluded. `Map.union`
has opposite precedence on conflicting entries. The HOL4 supplement
for `Set_extra.toOrderedListBy` returns an arbitrary list, which
need not agree with Isabelle. Three keys with a supplied operation
on only one side require a different comparison. These are
`Map.delete`, `Relation.relId` and `Machine_word.wordFromNatural`.
For independent Standard links the [natural injection proof][injection]
already relates the HOL4 external to the Isabelle body. Exclusion
from this check does not demonstrate a difference of values.

[spec-policy]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Supplied/Defs.lean
[supplied-agreement]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Supplied/Thms.lean
[pair-load]: ../../../Silmaril/Logic/Lem/Library/Word/Agreement/Selected/Thms.lean
[injection]: ../../../Silmaril/Logic/Lem/Library/Word/Agreement/Selected/Injection/Thms.lean

### Comparing installed iterations

The iteration installer records a single optional typed kernel in
`Elaboration.Primitives.iteration?`. No second copy of the two
terms is saved in the world. `bounded?`, `boundedLaw`, and
[`Iteration.Installed` and `retained?`][retained-iterations]
retain their bounded interfaces. `retainedFor?` takes the kind,
canonical key, dictionary and state types. It checks the arity and
types, then transports the symbol, terms and law along the actual
extension. It never resolves a later name or elaborates an arm again.

For a bounded call `Kernel.Implements` specifies the value after
at most the supplied number of steps. For an unbounded call it
requires every terminating trace to give the returned value. Where
no such trace exists the designated runtime returns the state
carrier's point. [`Scheduled.implements_iff`][iteration-pairs]
shows that this description determines precisely the existing
`Kernel.solution` for any valid supply. It leaves the computational
policy and the original certified arm obligations unchanged. The
domain and off-domain requirements go beyond the bare recursive
equation, which can have multiple solutions.

`Scheduled.iteration?` retrieves two installations and uses
`Compound.term?` on both open terms. With equal carrier
interpretations, `iteration_eq` yields agreement of the registered
symbols on **all** type assignments, dictionaries, transformations
and seeds. This uses the linked completion on both sides. It makes
no termination assertion and does not identify arbitrary solutions
of the equations. In particular, the pinned Isabelle
[`unbounded_lfp` replacement][seed] returns the seed even on
terminating inputs where the source grows the set. Doubling modulo
five from `{1}` returns `{1,2,3,4}` in the [source example][seed-test].
See the [recursion guide](lem-recursion.md) for the domain and
the exact condition for agreement with the replacement.

The [kernel regression][iteration-check] compares the
[bounded][set-bound] and [unbounded][set-tail] Set excerpts.
Omitting the union pair or asking for a different dictionary type
fails the check.

[retained-iterations]: ../../../Silmaril/Logic/Lem/Recursion/Iteration/Retained.lean
[iteration-pairs]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Iteration.lean
[seed]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L436-L438
[seed-test]: ../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Mathematical/Examples.lean
[iteration-check]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/IterationTests.lean
[set-bound]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem
[set-tail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem

### Whole mathematical library replay

```sh
lake build --wfail +Silmaril.Logic.Lem.CrossTarget.Collections.Tests +Silmaril.Logic.Lem.CrossTarget.Compound.Tests +Silmaril.Logic.Lem.CrossTarget.Compound.Library.Tests
python3 -B tests/lem/cross_library.py --compiled --output /tmp/lem-library.json --kernel-bool --release-widths
```

The [runner][corpus] uses the same checking profile as the
[Standard checkpoint][checkpoint]. It invokes the pinned
compiler with `-hol -isa` together, then passes each unchanged library
root and its import closure to Standard. The root comes first, followed
by the other modules from the printed environment in filename order.
Lem rejects [Transform][transform] before printing its environment.
Its single import supplies the closure for the Silmaril check.

For each successful emission, the runner requires a nonempty HOL4
script and Isabelle theory. It records SHA-256 hashes of the original
root and both outputs. It retains each target's first diagnostic, even
when that root cannot reach joint comparison. Each successful Standard
link reports counts of closed claims, open claims and qualified keys,
plus the root’s open claim keys and the names with type-only signatures. A successful comparison
identifies the rechecked alternatives and the common collection keys.
It also records whether the carrier and four Function agreement checks
succeeded. A declined check leaves equality open.
The `manual` field checks `Preceded` on the normalized rows.
`compare_manual` proves this is equivalent to acceptance in manual mode
for such a pair.

At [`3cc1b6bd77`](https://github.com/hiloopai/silmaril-lean/commit/3cc1b6bd77e9c638a30058df6c8feb6f051c5b10)
the original `List.lookupBy` linked. This raised the number of
successful pairs from 11 to 17 of 30. All 17 passed joint comparison,
manual mode and the carrier check. The additional roots were Either,
List, Num_extra, Show, Sorting and String. List contributed 137 closed
and 37 open obligations of its own. The runner retains the diagnostics
before checking its expectations. A new joint rejection on any
individually accepted library root fails the regression. Separate
acceptance alone is still insufficient for arbitrary source batches.

At [`bf1d82aa24`](https://github.com/hiloopai/silmaril-lean/commit/bf1d82aa24a67541903e406e1db416a8ce6ec360)
the default mathematical run also accepted Set, Map, Map_extra and
Word. All 21 pairs passed the joint, manual and carrier checks.
The other nine failed in both individual links.

For [Num][natPow], the replay requires all 1,428 original declarations
and 367 closed claims on each selection. Including Bool and
Basic_classes, that is 398 closed claims per selection. It checks
manual mode, equal carriers, the two rechecked keys and the checks
that recover both installed powers. See
the [numerical replay][numbers-replay] for the assertion positions
and selected power implementations.

For Function_extra, the check requires all 12 original assertions and
the open [THE_spec][the-spec] schema on both sides. With the imports
that is 433 closed and five open obligations per target. The four
ordinary Function operations still pass the agreement check in the
larger worlds. The counts here include the quantified specification.
Use [`Standard.TheSpec.validate?`](lem-standard.md#checking-the-named-specification)
to prove that separate obligation for a linked selection.

For six roots the `agreement` report checks the complete list of
shared claim labels against both developments. It requires a unique
match for each original label, including open lemmas. Each entry
in `claims` records the key and the first number of saved-definition
expansions that makes the comparison succeed.

| Root | Closed and open obligations compared, including imports |
| --- | --- |
| Bool | 22 |
| Basic_classes, Function | 31 each |
| [Tuple][tuple] | 41, including all three open lemmas |
| [Maybe][maybe], Maybe_extra | 58 each, including four open lemmas |

There are 68 distinct names. The check uses up to two passes,
intrinsic and nominal pairs and the pairs produced by
`Compound.checkFinal`. The `definitions` entries record the canonical
key and the line of each selection's retranslated job. These are
`pairGreater` and `pairGreaterEq` at lines 339–340 of [Basic_classes][basic],
and `maybeEqual` at line 44 of [Maybe][maybe]. The latter checks the
original binding in the presence of the inline override at line 47.
Other definitions have no individual final-instance certificate here.

For Num, Set and Map, the `libraryAgreement` report checks the
shared labels of the root file. It requires unique claim keys
throughout each development, including the unchanged imports, as
in `Compound.Named.atSource`.
It records the admitted numerical and collection keys and leaves
those definitions intact during up to three expansion passes. It
also uses structural equality, nominal operations and the scalar
payloads read by the lexer. Each claim has a pass count or `null`
when the comparison declines.

| Root | Named root obligations | Agreements required by the regression |
| --- | ---: | ---: |
| [Num][num-powers] | 367 | 293 |
| [Set][set-refl] | 89 | 8 |
| [Map][map-source] | 41 | 25 |

The matched Num assertions include `nat_test5` and `int_test5`.
Neither selection runs the OCaml power definition. The Set matches
include the open laws `union_in`, `difference_in`, `intersection_in`
and `isSubsetOf_def`. All four open Map lemmas match, including
`lookup_insert` and `member_insert`. The replay leaves the comparison of the
fixed-width power assertions open. It gives no local instance
replay for these root claims.

[num-powers]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1753-L1760

These are executable runs of the proof-producing checker. The kernel
regressions cover smaller inputs, including a changed tag and
target-dependent validity. Agreement in a common environment permits
both sides to be false. No emitted prover statement is validated by
this comparison.

[the-spec]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function_extra.lem#L35-L41
[tuple]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem
[maybe]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem
[numbers-replay]: ../../../tests/lem/library/numbers/Link.lean

The [checking profile][checking] is proved equal to
`Standard.mathematical`. Its interpreter supplies have no runtime
evaluators for noncomputable operations. The corpus run checks
installations without evaluating claims. The optional kernel check
separately proves the complete original Bool link under this profile,
equal carrier interpretations and all 22 Boolean assertions per target.
The report distinguishes pinned emission, separate Standard links and joint
acceptance. Use `--jobs 4` to check several independent roots at once.
Drop `--compiled` to interpret the whole file checker. Both
modes use kernel reduction for the optional proof.

[collections]: ../../../Silmaril/Logic/Lem/CrossTarget/Collections/Thms.lean
[collections-test]: ../../../Silmaril/Logic/Lem/CrossTarget/Collections/Tests.lean
[map-client]: ../../../Silmaril/Logic/Lem/Library/Collections/Client/Tests.lean
[map-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem
[transform]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L213
[corpus]: ../../../tests/lem/cross_library.py
[checkpoint]: ../../../tests/lem/checkpoint.py
[checking]: ../../../tests/lem/standard/Logical.lean
[defs]: ../../../Silmaril/Logic/Lem/CrossTarget/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/CrossTarget/Thms.lean
[identity]: ../../../Silmaril/Logic/Lem/CrossTarget/Identity.lean
[scope]: ../../../Silmaril/Logic/Lem/CrossTarget/Scope.lean
[inventory]: ../../../Silmaril/Logic/Lem/CrossTarget/Source.lean
[signatures]: ../../../Silmaril/Logic/Lem/CrossTarget/Signature.lean
[qualification]: ../../../Silmaril/Logic/Lem/CrossTarget/Qualification.lean
[grouping]: ../../../Silmaril/Logic/Lem/CrossTarget/Grouping.lean
[group-reader]: lem-elaboration.md#grouping-across-files-and-callbacks
[subset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L611-L620
[availability]: ../../../Silmaril/Logic/Lem/CrossTarget/Availability.lean
[absent]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean
[dispatch]: lem-classes.md
[symbols]: lem-symbols.md
[verifier]: ../../../Silmaril/Logic/Lem/Directives/Linker/Thms.lean
[agree-check]: ../../../Silmaril/Logic/Lem/CrossTarget/Agreement/Check.lean
[agree-proof]: ../../../Silmaril/Logic/Lem/CrossTarget/Agreement/Thms.lean
[chains]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Check.lean
[logical]: ../../../tests/lem/library/numbers/Logical.lean
[example]: ../../../Silmaril/Logic/Lem/CrossTarget/Examples.lean
[tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Tests.lean
[final-check]: ../../../Silmaril/Logic/Lem/CrossTarget/Replay/Defs.lean
[final-proof]: ../../../Silmaril/Logic/Lem/CrossTarget/Replay/Thms.lean
[final]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L467-L476
[rewrite]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L772-L810
[replay]: ../../../tests/lem/cross_target.py
[standard]: lem-standard.md
[development]: lem-development.md
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#target-specific-definitions
[specs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1730-L1794
[extend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1984-L2016
[effective]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L121-L180
[use]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1205-L1227
[walk]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3503-L3515
[lock]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2449-L2461
[add]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml#L164-L182
[undefined]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2722-L2741
[emit]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L493-L527
[labels]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2634-L2646
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem
[function]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem
[auto]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L156-L163
[aux]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3948-L3964
