# Lem list libraries

The [pinned library][lib] supplies ordinary definitions for every represented
function in List, List_extra and Sorting except List.(::). The
[constructor import][cons] already covers that specification. Its two
printer declarations use the same scheme. No other value or type is
installed by [Library.Lists.adapter][adapter].

## Composition

Combine the adapter for the selected target and existing type model before
the general directive handler. Keep the ordinary expression, recursion,
class, pattern, sugar and scalar policies. The [site table][sites] uses
canonical keys, including `List.++` for the ASCII spelling `append`.
It checks the whole lowered scheme, including the leading Eq dictionary
where required. The checker requires the lexical owner, the selected
target, the source formals and the actual backend expression. Theory
imports keep their order and scope. The two Isabelle Sorting imports are
separate jobs.

Only metadata is published. In particular, the hook cannot define a missing
value, change the runtime or install an expansion. [Records.repAt][thms]
recovers the resolved symbol after any checked extension and proves equality
of its interpretations at every type assignment. A matching text and type
do not prove that a source definition agrees with a backend constant.
Retain these jobs as foreign obligations. A named import of a theory does
not establish its contents.

## Recognizing the linked map and concatenation

[Lists.Mapping](../../../Silmaril/Logic/Lem/Library/Lists/Mapping/Thms.lean)
checks the saved definitions at a particular world. `map?` certifies
[List.map, count_map and map_tr](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L261-L289).
It checks the actual constructor and both reversing functions. `concat?`
takes the checked append symbol and verifies the right fold and
[its application](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L360-L365).
No imported printer establishes any of these values.

The initial list counter is supplied by an ordinary term. Its test
and next value are recovered as typed expressions under the inner
binders. The checker reinserts them into the cons arm of the existing
structural compiler and compares the whole saved expansion. Both
possible tails compute the ordered map, so the result holds for all
counters, independent of the dictionary implementations. The proof
does not establish that the test implements any particular cutoff.

Every certificate contains typed lookup and equality to the indicated
Lean function at every type assignment. `Certified.after` transports
both facts through a checked extension. A caller must also resolve the
actual names in its lexical scope. Missing expansions or incomparable
symbols can prevent recognition. The [tests](../../../Silmaril/Logic/Lem/Library/Lists/Mapping/Tests.lean)
exercise both selections and well-typed edits of the dependencies.

## Reproduction

```sh
root=Silmaril.Logic.Lem.Library.Lists
make check CHECK_TARGETS="+$root.Thms +$root.Tests +$root.Mapping.Tests +$root.Fold.Tests +$root.Fold.Literal.Thms +$root.Inline.Literal.Thms +$root.Inline.Null.Thms +$root.Inline.Check.Tests +$root.Inline.Check.Null.Tests +$root.Extra.Tests +$root.Extra.Literal.Thms +$root.Extra.Printers.Thms +$root.Index.Thms +$root.Unfoldr.Tests +$root.Sorting.Tests +$root.Sorting.Check.Tests +$root.Sorting.Literal.Thms"
```

The [tests][tests] link recursive library excerpts and a client with both
selections. To audit unmodified source bytes, pass each file's contents and
capitalized module name to `Library.Lists.Tests.inventory`. It parses the
file and compares all selected function printers with their preceding
specifications and aliases. This inventory uses the pinned Eq dictionary
and Maybe head. It does not elaborate the whole dependency closure.

| Source | HOL4 | Isabelle | SHA-256 |
|---|---:|---:|---|
| list.lem | 25 | 29 | `93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e` |
| list_extra.lem | 6 | 5 | `61fbad1433d392428692643d5002a1b3ac01142fc2ab7392aa156eebf75cecbe` |
| sorting.lem | 3 | 5 | `4a2ffdd0d80444f41aac0e6bc6c5c4c663cbbed912cbade4c4fbcca24230ef98` |

[lib]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[sites]: ../../../Silmaril/Logic/Lem/Library/Lists/Sites.lean
[adapter]: ../../../Silmaril/Logic/Lem/Library/Lists/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Library/Lists/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Library/Lists/Tests.lean
[cons]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Import.lean

## Linking the unmodified library

Run the [whole-file regression][replay] with a checkout of the pinned
sources. This command needs Lean and the library sources only.

```sh
python3 -B tests/lem/library/lists/verify.py /path/to/lem link
```

The driver checks the digest of all ten files. The common file linker
reads Bool, Basic_classes, Function, Maybe, Tuple, Num, Assert_extra
and the three list modules in that order. It uses the [mathematical
Standard profile][profile] and the [guarded unfoldr adapter](#opt-in-guarded-unfoldr).
For this replay the off-domain completion is the empty list. The
driver stores the mathematical operators without calling the producer
or running a universal quantifier.

| Module | Claims on each selection | Closed | HOL4 theory imports | Isabelle theory imports |
|---|---:|---:|---:|---:|
| List | 174 | 137 | 1 | 1 |
| List_extra | 21 | 17 | 0 | 0 |
| Sorting | 27 | 15 | 1 | 2 |

The driver checks each claim's name, kind, position and closure and
the ordered printers and theory imports above. The 169 closed claims
are the 168 assertions and the false lemma `List.list_update_index`.
Here closed means that no free term or type parameter remains. It
implies neither truth nor executability.

In each final world the driver requires [certificates for both folds][savedfold],
[all four Sorting functions and the negation of the actual insertion claim][savedSorting].
It also calls the partial selectors on a nonempty list and distinguishes
the source sort from a sort that reverses ties. These are executable
tests of linking and certificate discovery. Lean checks the proofs in
the certificate procedures and separately checks the literal excerpts
below. The full ten-file computation is outside the kernel. All
foreign printer jobs remain visible.

[replay]: ../../../tests/lem/library/lists/Link.lean
[profile]: ../../../tests/lem/standard/Logical.lean
[savedSorting]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Check/Thms.lean

## Native prover checks

The [native replay][native] compiles all ten unmodified files in
the import closure with pinned Lem. Each prover checks all 136 List,
17 List_extra and 15 Sorting **printed assertions**. The same
kernels check the following outcomes for all 54 named source lemmas.

| Source | Proved | Proved with order laws | Refuted |
|---|---:|---|---|
| List | 37 | | list_update_index |
| List_extra | 4 | | |
| Sorting | 9 | insertSort_2 and sort_5 | insertBy_1 |

The [four dictionary-based sorting statements][ordclaims] print
a free order dictionary. The replay binds the dictionary universally
and retains the unused `cmp` argument. Both permutation statements
hold for any dictionary. The sortedness proofs require a total
comparison for HOL4 insertion sort. For HOL4 quicksort and both
Isabelle sorts the proofs also require transitivity. Here totality
means that at least one direction holds even for equal arguments.
The aggregate counts refer to the generated statements, including
the equality and comparison operations selected by each printer.

The fallback in [List.list_update_index][updclaim] reads position
`e`, the element being inserted, which restricts the list to natural
numbers. Update position 1 of [7, 8] with 2 and read position 0.
The result is Some 7, but the claimed fallback gives None. Each
prover refutes the printed statement and proves the corrected law
at arbitrary element types. In Lean, [Equations.update_index][eqs]
uses the original position `i`. Even when both `i` and `n` must
be in range, `list_update_index_iff` shows that the printed law
holds for every such pair and every inserted value exactly on
lists of length at most one.

### Equations for target printers

The compiler also generates equations comparing the ordinary
clauses with their printed implementations. A recursive call inside
an equation may already use the target function. The [proof methods][methods]
check the following ordered inventory of **emitted equations**,
including source inlines.

| File | HOL4 | Isabelle |
|---|---|---|
| List | 25 proved | 28 proved |
| List_extra | 6 proved on their domains | 5 proved on their domains |
| Sorting | isSortedBy proved | isSortedBy, insertBy and insertSortBy refuted in general and proved with restrictions |

The native proofs establish termination of `map_tr`, `count_map`
and `splitAtAcc` where the generated theories defer it. The map
proof covers every counter including the switch to the tail-recursive
helper at 5000. The HOL4 partition proof accounts for the reversal
in its printer. Isabelle's findIndices proof tracks the initial
index of the helper.

The partial operations require nonempty lists, an in-range index
for nth or equal lengths for HOL4 zipSameLength. Isabelle's adjacent
sorting equation holds under transitivity. Its insertion clause
holds on sorted lists with a total antisymmetric comparison. Its
left and right insertion folds agree under totality, antisymmetry
and transitivity. The three negations use natural numbers with
successor, the empty relation and the universal relation respectively.

Counts of emitted equations and selected printer sites differ. The
[native replay][native] compares the names in the two inventories.
HOL4 emits extra equations for the splitAt and partition inlines.
Isabelle does the same for null, snoc and reverseAppend.

| Selected function printers | HOL4 | Isabelle |
|---|---:|---:|
| With an emitted equation | 30 | 33 |
| With a direct native law | 3 | 5 |
| Primitive cons | 1 | 1 |
| Total | 34 | 39 |

The primitive cons has no source binding. Its selected tokens are
the native list constructors. The direct laws use the generated
functions and the target library definitions.

- Both kernels prove that `listEqualBy p` agrees with list equality
  on all inputs exactly when `p` is equality. Isabelle proves the
  same characterization for `deleteBy p` and `remove1`. Singleton
  lists witness necessity. The [Lean comparison][linkedEq] also
  characterizes the equality method of the linked two-list recursion.
- Both kernels prove that the generated permutation test with
  structural equality is equivalent to native permutation. Isabelle
  proves that `lookupBy (=)` is `map_of` with the arguments exchanged.
- Isabelle proves that `sort_by` is `insert_sort_by`. Agreement
  with the source left fold uses the order laws above. HOL4 proves
  equality of `QSORT` and the generated `INSERT_SORT` under
  totality, transitivity and antisymmetry, by permutation and
  uniqueness of sorted output.

[linkedEq]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Compare/Thms.lean

These proofs concern the native theories. A compiler-generated
equation which already uses a printer on both sides can reduce to
reflexivity. The equation alone gives no independent identification
of a definition saved by the common Lean linker. The sections
below state those comparisons and the needed carrier interpretations.

### Running the native suites

Build `bin/lem` from the [pinned source][lib]. Use
[HOL4 b92a6db5][holrev] or [Isabelle2026][isarev] with the
[Word_Lib release][wordlib].

```sh
HOLDIR=/path/to/HOL python3 -B tests/lem/library/lists/verify.py /path/to/lem hol
python3 -B tests/lem/library/lists/verify.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

The script checks the release identifiers, hashes of original and
generated files, and ordered labels. It ports the HOL4 computation
flag, removes two empty HOL4 quantifier prefixes and supplies proofs.
It labels additional domain and order premises and negated
statements separately. Each source result and printer equation is
checked for free term variables, hidden hypotheses and oracle
dependencies.

[ordclaims]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/sorting.lem#L133-L170
[updclaim]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L786-L787
[methods]: ../../../tests/lem/library/lists/obligations.py
[eqs]: ../../../Silmaril/Logic/Lem/Library/Lists/Equations/Thms.lean

### Native unfoldr

The [compiler manual][delay] describes deferred termination. The
generated theories differ in the equations available before a proof
of termination.

- [Isabelle][isalaws] proves that a finite trace ending in `None`
  exists with output `ys` exactly when `unfoldr_dom (f,x)` holds and
  the generated `unfoldr f x` equals `ys`. The proof uses the actual
  partial induction, domain introduction and simplification rules.
- [HOL4][hollaws] proves the negation of the conjunction of the
  two hypotheses of the saved `unfoldr_def`. They require one
  well-founded relation covering the calls of **all** producers.
  A producer repeating its input contradicts the length equation.
  Independently, unfolding the primitive `WFREC` definition proves
  the stop result and the first element on every emitting input.
  Even at a self-loop its list is nonempty.

Consequently an empty off-domain completion in the
[opt-in link](#opt-in-guarded-unfoldr) disagrees with this native
HOL4 constant on a self-loop. The HOL4 checks do not identify its
entire output on arbitrary terminating runs. The native Isabelle
characterization uses the same two trace rules as
`Recursion.Unfold.Trace`. The two kernels check their results
separately.

[native]: ../../../tests/lem/library/lists/verify.py
[holrev]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[isarev]: https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/
[wordlib]: https://www.isa-afp.org/release/afp-Word_Lib-2026-10-26.tar.gz
[delay]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#termination-proofs
[isalaws]: ../../../tests/lem/library/lists/ListLaws.thy
[hollaws]: ../../../tests/lem/library/lists/ListLawsScript.sml

## Compiled folds

[Fold.certify][certify] compares the focus and the closed base and step
of the existing curried list compiler with typed lambda terms. It checks
the argument order and the use of the recursive answer. The raw source
spelling is immaterial here. [Matches.body][fold] proves pointwise equality
of the compiled definition with the indicated fold at any type assignment,
provided the data and list fragments have their standard meanings.
`Matches.after` follows the symbol through a continuation.
`Matches.targets_iff` characterizes exactly which fresh interpretations
satisfy the translated equations. It uses the original recursive arms,
standard list constructors and the repository's target model comparison.

[Fold.check?][savedfold] works in the final world of any checked link
with an active policy. It resolves the exported symbol, compiles a
template without free global symbols and certifies its recursive steps.
It then compares the compiled term with the saved expansion using the
world's symbol equality. Success returns the actual symbol with its
fold equation at every type assignment. `Resolved.after` preserves
the lookup and that equation under a checked extension. Failure to
recognize a definition is inconclusive. A change that discards every
head still links with the right scheme and printer but fails this check.

[savedfold]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Check.lean

The [regression][foldtests] obtains the actual compiled steps from ordinary
Lem syntax. Pass the original file text to `Fold.Tests.inspectFold` to
repeat the check on its two closed fold definitions. These are executable
source checks with a proof-producing checker. The mathematical results
apply to the typed certificate, independent of the parser. The HOL4
FOLDR order is `f b l`. [Isabelle][ilist] takes `f l b`. The inventory
checks precisely that permutation.

For a kernel-checked instance, import
[Library.Lists.Fold.Literal.Thms][literal]. The [literal][source]
contains both specifications, both bindings and all four printers.
The two type arguments inferred for each recursive reference equal
the identity assignment by function extensionality. After this rewrite,
the ordinary compiler and certificate checks compute in the kernel.
`Literal.certified` proves existence for each fold. `recorded` checks
the selected printer in the scope extended by the definition.
`compiled_value`, `after` and `targets_iff` give the actual polymorphic
values, preservation through checked imports and characterization by
the translated equations. Each unguarded binding is elaborated in
isolation. This is a proof about the excerpt and its typed equations.
It does not require success of the full library link.

[literal]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Literal/Thms.lean
[source]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Literal/Defs.lean

## Partial list operations

[Extra][extra] models the source equations with a parameter for the result
of each call to failwith. Head, tail, last and init agree with the usual
list operations on nonempty lists. Nth agrees with indexing below the
length and with [HOL4 EL][hol] applied index first. The proof for EL uses
only the nonempty equation of HD. Distinct choices on an invalid input
can give different observations.

For unequal lengths, zipSameLength returns the paired prefix followed by
the failure result. HOL4 ZIP takes a pair and its [pinned definition][zip]
truncates. Agreement is equivalent to equal lengths or an empty failure
result. The [scalar prover profile][scalar] chooses the distinguished point
of the result type. This is the empty list at list result types, giving
total agreement also for TL and FRONT. This conclusion does not apply to
an exception-raising implementation. It does not fix HD or LAST on an
empty list in a foreign model. The [head and tail regression][extraTests]
links the original pattern bodies and the scalar import on both targets.

### Parsed selectors

[Extra.Literal][selectors] checks both Standard links of the
[head and tail bindings][rows], their domain warnings, the named
failwith import and all three selected printers. The excerpt uses
just the import needed by these two definitions. Pass `false` for
HOL4 or `true` for Isabelle.

- `linked_ok` proves source linking succeeds. `head_value` and
  `tail_value` identify the exported functions at every type assignment.
  The proof recovers the actual message and type substitution from
  each saved body. `failure_point` obtains the semantics of the
  failwith call from its public key and installation job. It applies
  to any Standard link with that job.
- `reconstruct_iff` strengthens the source lemma head_tail_cons.
  Reconstruction holds exactly on nonempty lists. `after` transports
  both values through any checked extension.
- The [HOL4 clauses][hd-tl] and [Isabelle clauses][ilist] specify
  head and tail on cons and tail on nil. With standard list
  constructors, `equations_iff` and `isabelle_iff` characterize
  every satisfying interpretation. The empty head can be any
  element of its carrier. `completion_iff` shows exactly when an
  independent selector agrees with the linked head everywhere.
  Two Boolean completions disagree on nil.
- `isabelle` proves satisfaction of the translated equations in
  the model family induced by the Isabelle link. `hol4_instance`
  preserves and reflects each equation at a ground type in a
  standard agreeing model. With separated type operators and
  injective constant names, `hol4_model` constructs one such model
  satisfying every instance. These are comparisons with the defining
  clauses. No particular foreign completion of HD on nil is assumed.

### Recursive selectors and zip

[Extra.Printers][printers] uses the same [ordered recursive
rows][oreplay] as the recursion compiler. That replay proves
both Standard links succeed and identifies the exported functions
at all type arguments. It includes the reconstructed tail calls
and the exact error messages. The [comparison][printers] adds
the following results.

- The [LAST and FRONT clauses][lastfront] and the corresponding
  [Isabelle operations][ilist] leave only the value of last on
  nil open. `last_agrees_iff` checks that choice. `init_agrees_iff`
  gives the three necessary and sufficient clauses for init.
  `reconstruct_iff` gives the exact domain of init_last_append.
- `ordinary_zip` identifies zipSameLength with the separate
  [List.zip export][ozip], for all four pairs of selections.
  `zip_pair` gives agreement with the uncurried HOL4 ZIP on
  all lists. Only HOL4 prints zipSameLength as ZIP.
  `zip_agrees_iff` checks the exact message and carrier for
  agreement with an alternative total failure function.
- `after` transports all three results to the runtime of
  any checked extension. `Ordered.ListExtra.targets_iff`
  separately characterizes the solutions to the actual
  source equations with an arbitrary total failure function.

[printers]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Printers/Thms.lean
[oreplay]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/ListExtra/Thms.lean
[ozip]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Zip/Thms.lean
[lastfront]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L2130-L2167

[selectors]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Literal/Thms.lean
[rows]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Literal/Defs.lean
[hd-tl]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L132-L140

[certify]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Defs.lean
[fold]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Thms.lean
[foldtests]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Tests.lean
[extra]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Thms.lean
[extraTests]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Tests.lean
[scalar]: ../../../Silmaril/Logic/Lem/Library/Scalar/Defs.lean
[hol]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml
[zip]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L1790-L1818
[ilist]: https://isabelle.in.tum.de/dist/library/HOL/HOL/List.html

### Optional indexing and nth

[Library.Lists.Index.Thms][indexProof] checks the [index][indexSrc]
and [nth][nthSrc] bindings with their selected prover directives.
The [literal imports][indexDefs] retain the Maybe datatype, the
natural-number instances for Numeral, Eq and NumMinus, negation,
structural equality, and the scalar failwith specification. Import
lists are shortened to the required modules. The intervening warning
in List_extra names foldl1, so the excerpt omits it. HOL4 renames
index to list_index. Only Isabelle selects an external index printer.

`imports_ok` starts a Standard link with full predicate quantification.
`linked_ok` proves that continuing this link with the two parsed files
succeeds. `exported_values` gives the named values in the returned
development for **every** element carrier and distinguished point.
The proof checks the recursive descent on the tail, resolves the
numeric methods and identifies the constructors, tests and payload
projection of the allocated Maybe. It evaluates the saved nth body,
including the call to failwith at `"List_extra.nth"`. The printer
checker uses the same scheme comparison as the scalar adapter so
that equal nominal argument vectors can be compared in the kernel.

- `index_value` identifies index with optional lookup through
  `rep`, the isomorphism from Option to the allocated Maybe.
  `index_is_none`, `index_list_eq` and `nth_index` give the
  semantic versions of the source lemmas. Index returns Just of
  nth exactly below the length. At or beyond the length, nth
  returns the point of the element carrier.
- `targets_iff` characterizes the fresh symbol satisfying the
  translated recursive equations with the imports fixed. The HOL4
  model construction in `Arms.Targets` requires separated type
  operators and injective constant names. `after` preserves both
  exported meanings through any checked extension.
- `isabelle_index` characterizes agreement by the three
  [LemExtraDefs.index equations][indexTarget]. `hol4_iff` and
  `isabelle_iff` characterize agreement at a single list and index.
  Given the cons equation for HD, [EL][elTarget] takes the index
  first and returns HD [] outside the bounds. With the two cons
  clauses of [List.nth][ilist], an invalid index reduces to the
  value on [] at the index minus the list length. Each comparison
  requires that remaining value to equal the point only when the
  index is invalid. A Boolean example separates the completions.

These results concern a Standard continuation with the stated imports
and a comparison by defining equations. They leave the choice of a
foreign result on invalid input open.

[indexProof]: ../../../Silmaril/Logic/Lem/Library/Lists/Index/Thms.lean
[indexDefs]: ../../../Silmaril/Logic/Lem/Library/Lists/Index/Defs.lean
[indexSrc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L468-L489
[nthSrc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L111-L127
[indexTarget]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L75-L104
[elTarget]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L239-L248

### Opt-in guarded unfoldr

Standard [rejects][unfold] the unrestricted [List_extra.unfoldr][usrc].
A producer can return the same state forever. No finite list solves
the recursive equation there. To link under the terminating-run
interpretation, explicitly combine [Unfoldr.adapter][uadapter] with
the adapter of the Standard plan `p` for the chosen target `t`.

```lean
let a := (Unfoldr.adapter t p.groups outside).combine p.adapter rfl
Elaboration.linkFilesWith _ p.types a.hooks files
```

Here `outside : Unfoldr.Outside` chooses the list at each nonterminating
input. The adapter installs the existing mathematical
`Recursion.Unfold.complete`. It checks the canonical name, pending
scheme, allocated Maybe group, constructor resolutions, standard
scoped cons and both source branches, including the new seed of the
recursive call. Other bindings go to the usual handlers.
`adapterWith` takes a table certified equal to this interpretation
for clients that store it during linking. Neither interface decides
arbitrary termination.

- [`expansive` and `conservative`][umodel] apply at any fixed type model
  realizing the Maybe group. Every interpretation of the old constants
  extends to the fresh symbol, and consequences involving only those
  constants are unchanged. `Realized.after` transports the lookup and
  finite-trace law through any checked continuation.
- For the exact [recursion excerpt][unfold], [`linked_ok` and
  `solution`][ulink] identify the exported polymorphic symbol with the
  solution for the independently checked recursive body. `targets`
  uses that symbol in `Unfold.onDomain` and proves the existing
  `ClosedTargets` statement with its explicit accessibility predicate.
  `after` retains even the specified off-domain choices.
- The [client test][utests] re-exports the function in a separate
  module. It maps every finite list and distinguishes two completions
  on a looping producer. Replacing the successor seed with the old
  seed prevents the link on both selections.

The checked-body and target comparison uses the indicated imports and
the [recursion guide's][unfold] target assumptions. For a larger site
the rule supplies a structural check and a trace law. It does not
certify the other declarations or establish native termination.

[unfold]: lem-recursion.md#when-list_extraunfoldr-has-finite-outputs
[usrc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L161-L168
[uadapter]: ../../../Silmaril/Logic/Lem/Library/Lists/Unfoldr/Adapter.lean
[umodel]: ../../../Silmaril/Logic/Lem/Library/Lists/Unfoldr/Defs.lean
[ulink]: ../../../Silmaril/Logic/Lem/Library/Lists/Unfoldr/Thms.lean
[utests]: ../../../Silmaril/Logic/Lem/Library/Lists/Unfoldr/Tests.lean

## Equality and sorting

[Equality.method][eq] projects the first method of the catalogued
dictionary. Structural equality of that method suffices for equality
of lists, membership, prefix, distinctness, first-key lookup, removal
of the first occurrence, and permutation with multiplicities. The law
of Basic_classes.unsafe_structural_equality supplies this premise when
it is the selected method. Class membership alone does not.
An always-true comparator gives a false permutation claim even on
singleton Boolean lists.

The [sorting theorems][sort] compare the source equations with
[HOL4 sortingTheory][hs] and [LemExtraDefs][is]. Predicate results
are read as relations by testing for true.

- HOL4 SORTED checks adjacent elements. Isabelle sorted_wrt checks all
  earlier/later pairs. Agreement on all finite lists is equivalent to
  transitivity. The successor relation on [0, 1, 2] separates the checks.
- Lem keeps an existing head when it precedes the new value. Isabelle
  inserts before the head when the new value precedes it. For a total,
  antisymmetric relation the insertions agree on pairwise-sorted
  inputs. Inserting 1 into [1, 0] with ≤ separates them.
- Lem builds by a left fold. Isabelle insert_sort_by and sort_by use
  a right fold. HOL4 QSORT partitions the tail, reversing both parts.
  The proof identifies PART with the two reversed filters, then proves
  permutation and sortedness by induction over the recursive calls.
  Under totality, antisymmetry and transitivity, uniqueness of a sorted permutation
  gives equality of the entire results. A comparator tying distinct
  elements can distinguish QSORT from the source sort.

The source lemma [Sorting.insertBy_1][insclaim] assumes only
transitivity. It is false. Take the comparator that always returns
false and insert true into the sorted singleton [false]. HOL4
gives [true, false] and Isabelle gives [false, true]. Neither is
sorted. Both native suites check this example and a sufficient
condition for their own insertion. `insert_preserves_iff` proves
that for the adjacent test, totality alone is necessary and
sufficient to preserve sortedness on every input. Totality here
includes comparison of an element with itself. The Isabelle proof
for all-pairs sortedness also uses transitivity.

[insclaim]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/sorting.lem#L129

[Standard regressions][sortTests] retain the ordinary insertBy,
insertSortBy and sortBy definitions and observe the source tie behavior
for both targets. They check the counts of foreign jobs for List,
List_extra and Sorting excerpts. The equation comparisons are independent
of these executable tests. They do not identify all typed lowerings of
arbitrary source text with the algorithms.

### The linked Sorting functions and claim

[Sorting.Literal][sortlit] checks a Standard link of the [original
bindings][sortrows] for both target selections with full predicate
quantification. The excerpt includes the actual Bool conjunction and
implication, scoped cons, List.foldl, the four Sorting exports, their
selected directives and the complete insertBy_1 claim. It uses short
import lists and omits unrelated declarations and dictionary-based
wrappers. See the [pinned Sorting source][sorigin].

- `sorted_value`, `insert_value`, `sort_value` and `alias_eq` identify
  the four resolved values at **every** pointed carrier and comparator.
  The kernel checks the two nested pattern tests, the comparison argument
  order, the argument order of the left fold and the inline alias.
  The fold keeps both the original tail and its curried recursive answer.
  `after` preserves all four identifications through checked extensions.
- `perm` requires no order laws. `hol_sorted` gives the adjacent test.
  `isabelle_sorted_iff` characterizes agreement with the all-pairs test
  exactly by transitivity. `isabelle_insert` and `ordered` apply the
  insertion and sorting hypotheses above. `ties` distinguishes the
  linked HOL4 selection from quicksort with a comparison tying both
  Boolean values.
- `obligation_iff` recovers the actual quantified statement at
  `Sorting.insertBy_1`. `refuted` uses the empty relation on Bool.
  `refuted_after` retains the counterexample in later files.
  `hol4_invalid` and `isabelle_invalid` transfer this countermodel by
  model expansiveness, for any HOL4 name supply. Their rooms restrict
  models by the pinned development contract. These translations interpret
  the source, which keeps its own insertion order on both selections.
  The separate prover checks test the output of the foreign printers.

### Checking a later world

[Sorting.Check.resolved?][savedSorting] takes the pattern primitives
of the linked world and evidence of an active policy. It compiles
[typed templates][sortTemplates] with the usual list recursion compiler
and compares the saved bodies using the world's symbol comparison.
It checks the scoped cons, the left fold at a list accumulator,
the comparison and recursive call, the two inner patterns and the alias.
The result records the canonical symbols and all four equations at
every type assignment. `Resolved.after` retains them under extension.
The [regression][sortMutations] rejects reversed comparison arguments
and an ignored accumulator even when the original printers still link.

In the full library the selected Bool overrides expand conjunction and
implication into conditionals. `refuted?` locates `Sorting.insertBy_1`
and compares the complete typed sentence after beta contraction with
a template using the observed full quantifier and the standard Boolean
connectives. `matrix_iff` proves that the quantified formula at each
carrier holds exactly if every transitive comparator there is total.
The empty relation violates totality even on the distinguished point.
Success gives a named obligation and a proof of its negation. The
[link regression][replay] also changes the premise to refer to the
result of insertion. The checker declines to refute this implication.
Failure to find any certificate is inconclusive.

[sortTemplates]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Check/Defs.lean
[sortMutations]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Check/Tests.lean

[sortlit]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Literal/Thms.lean
[sortrows]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Literal/Defs.lean
[sorigin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/sorting.lem#L72-L155

[eq]: ../../../Silmaril/Logic/Lem/Library/Lists/Equality/Thms.lean
[sort]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Thms.lean
[sortTests]: ../../../Silmaril/Logic/Lem/Library/Lists/Sorting/Tests.lean
[hs]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/sort/sortingScript.sml#L564-L755
[is]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy

## Other ordinary definitions

The [list equations][equations] apply directly to a function at a
fixed carrier assignment. Supply the displayed nil and cons equations,
or the zero and successor equations, for an implementation. They
determine its value on every input. Arithmetic on lengths and indices
uses the standard natural number operations.

| Source | Target interpretation |
|---|---|
| null, length, append, snoc, reverseAppend, reverse | Emptiness, length, concatenation, and reversed input followed by the accumulator |
| map | The two loops agree with map at every counter. Below 5000 the counter increases, otherwise the tail uses map_tr. The reverse accumulator is prepended in forward order. |
| concat, all, any, filter | Flattening, universal and existential tests over list members, and order-preserving filtering |
| partition, reversePartition | Two stable filters. HOL4 PARTITION reverses their order of elements. The HOL inline reverses the input to compensate. |
| splitAt, take, drop | The initial reversed accumulator is empty. Splitting beyond the length returns the entire input and an empty suffix. |
| genlist, replicate, update | Mapping over the range from zero, repetition, and replacement at a zero-based position. Out-of-range update leaves the input unchanged. |
| index, find | Optional indexing and first matching value. `index_maybe` specializes the option isomorphism to the allocated Maybe datatype. |
| findIndices, findIndex | The increasing counter equals an offset added to all indices in Isabelle's successor-map recursion. Membership and the first match are characterized separately. |
| zip, unzip | Truncating zip and the pair of maps in [list_unzip][unzip] |

`map_solution` and `split_solution` exhibit solutions of both systems
of accumulator equations. Outside the literal results, using these
uniqueness theorems for an arbitrary linked body still requires
identifying its operational equations. The exact printer inventory
does not supply that evidence.

[equations]: ../../../Silmaril/Logic/Lem/Library/Lists/Equations/Thms.lean
[unzip]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/Lem.thy#L79

## Selected inline equations

[Inline.Evidence][inline] describes the four replacements in List whose
right sides differ from the preceding definitions. [Evidence.same][same]
proves equality in the designated frame at every assignment.
`Evidence.after` transports both typed terms along any checked extension.
`Same.isabelle` and `Same.hol` apply under the respective target
representation conditions. The input equations concern the meanings of
the referenced terms. They need to hold at every assignment.

| Replacement | Equations used |
|---|---|
| Isabelle null | The two source cases, standard nil and an exact test against the empty list. Lifted list equality needs no law on element comparison for this test. |
| Isabelle reverseAppend | Both recursive clauses of append and reverseAppend, and the call defining reverse. |
| HOL4 splitAt | Standard pair construction. Take and drop must project the first and second results of the original splitAt. No bound on the index is needed. |
| HOL4 partition | The clause for reversePartition and involutivity of reverse. The two reversals cancel for any original partition function. |

[Inline.Literal.certificate][icert] discharges the reverseAppend case
on the [parsed bindings][isource]. It imports the scoped constructor,
compiles both recursions in that scope, transports the second body
through the first extension and checks reverse and the selected inline
at their respective sites. `compiles`, `value` and `agrees` need
no assumed equations. `after` gives the directive linker's denotation
in any checked continuation, including open instances via
`Denotes.instances`. This certificate is for the indicated excerpt.
Standard's default automatic verifier is a separate procedure.

[inline]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Defs.lean
[same]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Thms.lean
[isource]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Literal/Defs.lean
[icert]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Literal/Thms.lean

[Inline.Null.certificate][ncert] discharges the Isabelle empty-list test.
The [excerpt][nsource] links the original two-row negation, Eq class,
default instance, both selected equality overrides and both cases of
null. In the subsequent scope the existing expression hooks check
the right side of the parsed inline. Kernel reduction identifies its
value on any list with the [proved structural comparison][neq]
at the list carrier. `test` characterizes the result, `ordinary`
evaluates the two pattern cases, and `after` retains their agreement
at the canonical symbol. Full Boolean predicate quantification supplies
the equality interpretation. The proof neither enumerates the element
type nor assumes an equality law for a user-defined instance.

[nsource]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Null/Defs.lean
[ncert]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Null/Thms.lean
[neq]: ../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Thms.lean

## Automatic verification

[Inline.Check.verify][verify] is a proof-producing directive
verifier. Supply it as a fallback to `Directives.Linker.hooks` alongside
the ordinary verifier. It uses `World.symbolEq` for the shared
[symbol and type-argument comparison][cmp]
after beta contraction. On success it proves equality of the actual
candidate with the preceding canonical symbol in the world's runtime.
A missing symbol, unrecognized body, or undecided symbol identity
can yield no certificate.

- For reverseAppend the verifier checks the saved constructor against
  the ordinary list constructor. It runs the existing recursion compiler
  on [typed arms][binary], compares the results with the two saved
  definitions and checks the call defining reverse.
- For partition it checks reversal and the reversePartition clause.
  The original partition can be any function of the specified type.
- For splitAt it checks the two tuple pattern definitions, the projection
  calls and the pair of results. This proof works for any preceding
  splitAt of that type.

The key selects the proposed equation. The verifier checks the entire
replacement, including argument order. These procedures use existing
definitions and leave the runtime unchanged. They do not implement
backend printers or authorize unknown global symbols.

The [regression][inline-tests] links the ordinary bindings with and
without the selected inlines, using the same directives, scoped
constructor, pattern and recursion components. It checks results in
a separate client, and rejects changes to the candidate, append,
reverse, reversePartition and drop. Its splitAt returns the input
and its reversal to distinguish the two projections. This variant
tests the general projection result. It does not stand for the
numeric splitAtAcc in the library. For Isabelle null, the proof above
is independent of automatic verification.

[inline-tests]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Tests.lean
[verify]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Thms.lean
[cmp]: ../../../Silmaril/Logic/Lem/Directives/Linker/Agreement.lean
[binary]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Spine/Thms.lean

### Automatic empty-list test

[Directives.Linker.hooksAt][hooksAt] takes a `SiteVerifier` with the
preceding world, its policy and type model identities, and the local
scope. The ordinary `hooks` remains available. Both paths use the same
source, type, publication and equation checks.

For [Check.nullAt][nullAt], use
[`NullImports.ofRuntime`][imports] with the pattern tests and the full
predicate interpretation in this world. Candidate factory keys come
from `info.context.factories.map Prod.fst` in the class inventory of
the visible namespace. Primitive symbol comparisons are needed for
both the pattern and quantifier components.

The checker compares the saved null cases with the empty-list pattern
test and the saved structural equality with the existing Leibniz body.
The candidate must compare its argument with the standard empty list
using the structural symbol or the first method of the identified
factory at the list carrier. The factory can mention the equality
symbol or contain its expanded body. The checker recovers the
remaining fields from the saved definition and compares the entire
dictionary with the proposed pair. The projection proof works for
arbitrary remaining fields.

The [kernel regressions][nullTest] run the common file linker on the
parsed definition followed by the Isabelle inline. They check that
the extension records a replacement of List.null. In an independent
check at the original definition, removing the factory hints or
changing the parsed operator to inequality prevents certification.
[Standard.Prepared.verifyAt][standardVerify] includes both list
verifiers. For null it supplies the visible factories, pattern tests
and full predicate interpretation. The proof uses full quantification
even though the verifier never runs the universal quantifier.

[standardVerify]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean

[hooksAt]: ../../../Silmaril/Logic/Lem/Directives/Linker/Hooks.lean
[nullAt]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Null/Thms.lean
[imports]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Null/Defs.lean
[nullTest]: ../../../Silmaril/Logic/Lem/Library/Lists/Inline/Check/Null/Tests.lean
