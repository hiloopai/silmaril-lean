# Higher Lem expressions

[The public API](../../../Silmaril/Logic/Lem/Sugar.lean) lowers higher Lem
expressions into the existing rank-one Core. Import `Silmaril.Logic.Lem.Sugar`
and open `Silmaril.Logic.Lem`.

```sh
s=Silmaril.Logic.Lem.Sugar
make check CHECK_TARGETS="+$s +$s.Tests +$s.Adapter.Tests +$s.Examples.Thms +$s.Standard.Thms +$s.Standard.Tests +$s.MaybeBlock.Thms +$s.Standard.Logical.Thms +$s.Standard.Logical.Backend"
python3 -B tests/lem/sugar.py
```

The optional [pinned replay][replay] checks `test48` through `test62`
in [`basic_exprs.lem`][basic]. The [executable fixture][fixture] links
fourteen original definitions with Boolean signatures and conjunction.
It interprets numerals only at a checked `nat` type. Eleven claims
and sixteen membership probes check the Core runtime on both selections.
The [polymorphic proof](#a-type-parameter-absent-from-the-boolean-result)
covers test 58 for every pointed interpretation of its unused binder.
On both targets, the [standard file linker][unified] also runs the unchanged
client [`do_notation.lem`][blocks] and a separate file of probes. The fixture
supplies a `maybe` declaration, `Num.Numeral` and `Num.NumAdd` instances at
`nat` and a re-export of `Num` through `Pervasives_extra`. These are test
imports. The replay checks that the exports of tests 2 and 3 retain the
scheme `forall 'a. maybe 'a`. The first four results are
`Just 4`, `Nothing`, `Nothing` and `Just 3`. Test 6 applied to `M.return`
and 3 gives `Just 10`. Test 5 gives `Just (1,1,1)` with the optional
case interpretation described below. Three further claims check
constructor patterns over empty and inhabited domains after a typed import.
A list monad test infers the types of unannotated numerals in a pair
from the result. It shadows a Boolean with a natural number and checks
the list `[1,3,1,2,2,2]`.

The [pattern examples][pats3] and [warning example][warn] supply
six more original quantifiers. With a ground natural comparison,
the replay checks the three kinds of empty domain and two functions
ranging twice over the same list. The selected predicates hold on
the singleton and fail on two rows with different first components.

The driver compares the two original definitions with
[`Sugar.Standard.Logical.Pats3.query`][backend].
`Pats3.linked_ok` checks them on either selection without any prelude
or full quantifier. For arbitrary pointed types, lists of pairs and
Boolean predicates, [`Pats3.both_iff` and `Pats3.first_iff`][logicalthms]
prove that the result is true exactly when the predicate holds at
every pair of rows in the list. Test 54 passes both components of
the second row. In test 55 the wildcard drops its second component.
The native [HOL4](../../../tests/lem/sugar/productScript.sml) and
[Isabelle](../../../tests/lem/sugar/Product.thy) replays prove the
same two equivalences for the printed definitions.

With full quantification, [`Sugar.Standard.Logical.Projection`][backend]
checks the record and implicit set in [`basic_exprs` test 66][projected].
Its test prelude installs nominal structural equality and the natural
numeral instance. `linked_ok` certifies the text entry point and
`exported` proves the exact monomorphic type `set nat` for either
target and every full predicate interpretation. The checker never
invokes the quantifier. The replay compares both declarations at the
pin. [`Projection.contains_iff`][logicalthms] proves membership
exactly at 2. The proof uses the record's constructor and getter law,
Leibniz equality and the installed numeral operation.

[`Sugar.Standard.Logical.Basic`][backend] links six original unsigned
definitions from the same file. Each is checked separately, without
test imports. The [value theorems][logicalthms] allow either target,
every certified full predicate interpretation and arbitrary pointed
carriers.

| Tests | Theorem | Result |
| --- | --- | --- |
| 48, 49 | `full`, `explicit_eq` | Both sets contain every element. |
| 50 | `plane_full` | Every pair belongs. |
| 51 | `product_iff` | A pair belongs iff the predicate holds on its first component and its second occurs in the list. |
| 53 | `empty` | No element belongs. |
| 62 | `seconds_eq` | The result is `map snd`, including repetitions and independent of the first argument. |

The pin reports `SetType` constraints for the polymorphic sets. The
logical interpretations use characteristic predicates and require no
comparator. The certificates concern these target types. They do not
infer an OCaml ordering dictionary.

The [qualified test 51](../../../tests/lem/sugar/Qualified.lean)
uses the same declaration with a small class and pair instance.
`Classes.Reconstruction.Linked.source?` recovers the original
installation, its ordered constraints, and the term in the preceding
world. Reversing the two constraints is rejected even though both
lower to Boolean slots. The sugar proposer reads the open body at
that site. For every certified predicate interpretation, type
assignment and dictionary environment, `exported` identifies the
applied export with that tree's direct meaning. `member` and the
induced target readings give the product law above for arbitrary
sets and lists. Run this kernel fixture with `--whole`, which also
[checks the full library imports](#checking-the-original-imports).
Native filtering and image operations can differ on infinite inputs.

The [backend collection examples][collections] add forty definitions.
The replay links 38 original bodies in one file on each target.
It uses the original datatype declarations, the catalogued `Set.union`,
natural comparisons and ground instances.
It probes thirteen sets at 0 through 24, compares nine lists in full,
checks fifteen Boolean results and applies `test71` to three nested
lists. This covers dependent ranges, refutable constructor and list
patterns, repeated outputs, and empty collections. The other two
definitions, `test30` and `test38`, quantify over an inner `set nat`
variable. The replay checks the specific rejection for missing full
quantification in the executable profile. It also matches both source
definitions against the [kernel certificate][backend] for the logical
profile. `Backend.linked_ok` proves that both link with the supplied
natural numeral instance and comparison. `Backend.image` and
`Backend.universal` project the exports at `set (set nat * nat)` and
`bool`. [`Backend.contains_iff` and `Backend.universal_false`][logicalthms]
give the values of the **original** exports. The first theorem quantifies
over arbitrary characteristic predicates and natural numbers. The second
uses 5 from the last inner set as a counterexample. The
[proofs of the numeric operations][numericproof] establish that the
payload survives the change of carriers and that the installed
`natFromNumeral` and `natLess` denote identity and strict comparison.
The kernel reduces the dictionary calls in these bodies.

[`Elaboration.checkAscription_eq`][ascription] proves equality with
the previous use of `requireType`, including its error. The checker
moves the annotation proof to the synthesized type. The original
term can then reduce even when a nominal type's argument functions
are equal only pointwise. A second regression specializes a two-slot
map type in a quantified source definition.

### A type parameter absent from the Boolean result

The [test 58 certificate][unused] links the original unsigned declaration
`let test58 = exists x y . x`. The pin exports `forall 'a. bool`.
The [source rule][projectionrule] covers an existential or universal
over two distinct unrestricted names whose matrix is exactly one of
those names. The matrix forces the observed binder to Boolean. The
checker keeps one rigid type parameter and requires a binder at that
type in the checked lowering. Both quantifiers remain in the term.
No monotype is selected for the unused name.

With the inferred scheme or an explicit `val`, an unrestricted
query in an empty local scope can assign its single
rigid parameter to one unresolved binder absent from the matrix.
The collector must have visited the children, no annotation in the
matrix may name a type parameter, and the binder's slot must occur
in none of the collected constraints. A nested implicit set can
capture a local name even if its syntactic candidate list is empty.
`Unused.linked_ok` proves text linking for either selection given a
full predicate interpretation. [`Unused.holds_true`, `independent`
and `targets_true`][logicalthms] apply to every pointed carrier. Take
`true` for `x` and the carrier's point for `y`. The default executable
profile declines unrestricted quantification at the hidden type.
For a constant predicate, [`eval_someWhere_const`][constdomain]
requires a member of the domain as well as truth of the predicate.
An empty list or set contributes no witness.

The pin's [free-variable check][checkvars] counts expression types
but [skips bare quantifier binders][barevars]. It accepts both this
declaration and a bare alias of it at `forall 'a. bool`. Both
selections reject `let bad = exists x y . y x` because the type of
the argument is observed and unconstrained. Standard rejects that
use too. Ordinary `Proposed.unique_args` still requires every
parameter to occur in the exported type. `QuantifiedProjection.ambiguous`
exhibits two distinct substitutions with the same result type.
`Unused.erased_rejected` applies the [specialization laws][specializations]
to the actual saved body. Substituting `bool` or `nat` changes a lambda
domain. Both terms have the same result and the same fully erased tree.
The ordinary inference checker rejects that tree in every parameter scope.
The [native checks](#native-collection-equations) describe the
different treatments of the hidden parameter by the two provers.

#### Forwarding a scheme through a bare name

```lem
import Basic_exprs
let use = Basic_exprs.test58
let another = use
```

When principal inference fails on a bare unsigned global, the
[definition checker](../../../Silmaril/Logic/Lem/Elaboration/Code/Check.lean)
can keep the resolved scheme intact. This fallback requires a hidden
parameter and an unambiguous tuple grouping. Resolution uses the
preceding world and respects reservations and root hooks. The
[admission rule](../../../Silmaril/Logic/Lem/Elaboration/Code/Defs.lean)
records the source path, canonical key, lookup at the same scheme
and a reference with the identity substitution. The
[reconstruction rule](../../../Silmaril/Logic/Lem/Reconstruction/Defs.lean)
requires the same evidence.

[`SchemeAlias.spec`][specializations] proves that specializing the
alias forwards the entire argument vector to the original symbol.
Both values agree at each assignment in **every** interpretation,
even when the symbol depends on a hidden argument. This result
does not require the symbol's value to be independent of its type.
`SchemeAlias.erased_rejected` proves that implicit checking fails
at any result attained by two distinct substitutions. A ground
signature or an enclosing Boolean conditional cannot supply the
missing argument. Use `Shallow.Value.apply` with an explicit
assignment to read the polymorphic value.

[`Unused.aliased_ok`][unused] checks the second file by
`Standard.linkAfter`. The [named proofs][logicalthms] check the
saved identity instance and both induced readings at every pointed
carrier with full predicate quantification. The pin retains the
same scheme on these two aliases. With mixed visible and hidden
parameters it can renumber them. For a signed `forall 'a 'b. 'b -> 'b`,
the pin reports the bare alias as `forall 'a 'b. 'a -> 'a`.
Standard retains the registered slot order. The two type profiles
correspond by exchanging the slots.

### Checking the original imports

Run `python3 -B tests/lem/sugar.py --whole` from the checkout with the
[pinned compiler's build dependencies][compiler]. The
[driver][whole] checks the 28 library files identified by Lem's printed
module environment. They include both `List` modules, both `Set`
modules, `Maybe`, `Map`, `Relation`, `Num`, `Word` and `Machine_word`.
The driver checks the unchanged [do file][blocks] with the same imported
world on both the strict and completed paths. It verifies the canonical
identity and exact scheme of every public test. Separate computable
probes observe the results. In addition to the six probes above, test 6
applied to a function incrementing each argument returns `Just 14`
from 3. Two other inputs reach `Nothing` at different actions.

The base uses the [shared library supplements][supplies]. They provide
the mathematical Standard profile, release word widths,
guarded `unfoldr` with an empty list off the termination domain, and an
explicit empty-list interpretation of HOL4's arbitrary ordered-list
function. No sorting or enumeration law follows from that choice.
The driver checks that the dependency list enables exactly the required
supplements. Given enabled word widths, `replay_eq` identifies the
stored supplies with these mathematical interpretations. The test
does not execute the noncomputable operations, discharge
the imported claims, or claim that every external site has a source body.
Test 5 is the only reason for specifying the additional completion of
an unmatched do pattern. Strict linking reports the location of that
pattern. The original computation reaches the successful arm.

For a host that combines several adapters, `Sugar.Standard.extendComponent`
lifts the inclusion of the standard rules through the extra symbols.
Pass that inclusion, the completion symbol and the host hooks to
`Sugar.Standard.completeDo`. [`completeDo_declarations` and
`completeDo_other`][docheck] prove preservation of the host's
planning, proposals and keyed installations and of expression dispatch
outside do with the same recursive callback.

Each selection prints a JSON record with the two revisions, the
dependency list and separate results for the following checks.

* `wholeRoots` reports the first Lean error or the job count for each
  other complete client. It also records whether Lem rejected the file,
  checked it but failed to print it, or emitted target code. Two
  other tests with collection syntax, `renames.lem` and `val_spec.lem`,
  [fail in both parsers](lem-surface.md) before linking.
* `slices` checks 76 canonical export schemes at their original module
  names and source spans. These use subsets of the declarations in
  `basic_exprs` (22), `exps` (46), `pats3` (5), `warn`,
  `typing_problems` and `holtest` (one each). No source annotation
  or operator is supplied by the test. The reserved Boolean conjunction
  in test 61 constrains both empty domains through its installed type.
  The original arguments and operator are still checked.
* `readBodies` counts 90 exact source readings per selection. These
  cover the 76 unsigned slice exports, all six do blocks, and the eight
  bodies in the `Sets` slice with two added signatures. The
  [reader fixture](../../../tests/lem/sugar/Reading.lean) combines the
  [sugar forms](#reading-the-original-expression) with scalar literals,
  class references, marked inlines and records under the supplemented
  policy. It applies the lowering and designated interpretation laws
  to each successful certificate. A comparison on the extra primitive
  identifies the completion in the saved fifth block. Omitting that
  symbol rejects just that block. These are executable checks of
  certificate search. No claim that the kernel reduces the entire
  import closure or that native backends agree on infinite sets follows.
* `compilerSetProfiles` lists the pinned source constraints for nine
  polymorphic definitions. Five empty displays and two images of
  a single name require `Basic_classes.SetType` on parameter zero.
  `Basic_exprs.test50` and `test51` project pairs. The imported pair
  instance requires `SetType` on parameter zero followed by parameter
  one. The [class proposal](lem-classes.md) uses the original scope
  for implicit names, and distinguishes unrestricted, set and list
  generators. Neither a bare name nor a list generator itself requires
  a dictionary. The fixture checks the installed class identities and
  indices, opens exactly those arguments in the saved term, and reads
  the body with the last dictionary at local index zero. Its
  interpretation law holds for every dictionary argument. Comparing
  only lowered types would miss a swapped pair of requirements because
  the comparison method is inactive on both prover targets.
* `expsSubset` repeats the 46 scheme and 15 value checks with every
  declaration of `exps` except [test 67a][justlet] and [test 81][emptyformal].
  The 87 jobs retain the earlier declarations and all their effects on
  scope. The `Just` let pattern matches the particular constructor
  supplied to it. The function pattern in test 81 accepts only pairs
  whose second component is an empty list. Neither pattern covers its
  whole input type. The driver records both omissions by name and
  reports the untouched file independently in `wholeRoots`.
* `lists` observes 15 `exps` exports. The two numeric cons chains
  both yield `[1,2,3,4,5]`. All nine list comprehensions preserve order
  and multiplicity, including the empty results for nonmatching list
  patterns. The four universals include a query applied to three nested
  lists. These checks use the imported numeral and addition methods.
* `crossProducts` evaluates both `pats3` list universals at Boolean
  pairs. It checks the empty domain, a singleton and two domains of
  two distinct pairs. A pair of rows agreeing only at the first
  component distinguishes the two predicates. The remaining exports
  undergo signature and source checks without executing their bodies.
* `withoutSignatures` records the original results before any hints.
  `addedSignatures` checks ten more exports separately.
  In `typing_problems` test 2 the two predicates receive the same
  ground signatures as the preceding example. `holtest` test 13 receives the source
  equality constraint. In `sets`, which Lem rejects
  at the ambiguous numeral in `s2`, the test keeps all eight definitions,
  supplies natural types for `s2` and `inc2_set`, and omits eight
  signatures with no bodies. All library dependencies remain unchanged.
* `Holtest.test11` checks the Boolean export after annotating the
  otherwise ambiguous zero as a natural number. Unlike the preceding
  signatures, this is an edit inside a body. The driver also reports
  the original diagnostic.

## File linker

```lean
import Silmaril.Logic.Lem.Sugar
open Silmaril.Logic.Lem

def collections := Sugar.Adapter.standard .hol (Sugar.Sets.realizes_bind Core.TypeModel.unit)
def inputs : Elaboration.Sources :=
  [("b.lem", "import A assert p : exists (x IN A.s). x"), ("a.lem", "let s = {true}")]

def checkInputs := (Elaboration.linkSourcesWith _ _ collections.hooks inputs).map
  fun d => d.development.claims.map Elaboration.Claim.run
```

The [kernel-checked examples][proof] prove success and `[true]` for these files.
They also prove that the exported definition `every p = forall n. p n` returns
true exactly when `p n` is true for every natural number. In the executable
component, `Examples.bounded` proves that a parsed `forall (x IN {a;b;a}). p x`
holds exactly when `p a` and `p b` hold, for arbitrary naturals and predicates.
`Examples.pairs` proves that the following definition links and returns
`[f [] b, f [] false, f [] b]` for arbitrary `f` and `b`. The element
determines the type of the empty lists. Occurrences of `b` in the domain
refer to the outer parameter. The inner `b` ranges over the second components.

```text
let seq (f:list nat -> bool -> nat) (b:bool) =
  [f xs b | forall ((xs,b) MEM [([],b);([],false);([],b)]) | true]
```

* [`Sugar.Adapter.standard` and `logical`][standard] are
  `Elaboration.Adapter` components. Use `Adapter.combine` at a common target
  and type model, or supply a `Component` with `Rules.Included` and a faithful
  inclusion of the seed. `linkAfter` continues from checked imports.
* Use `I.bind Sugar.Sets.head Sugar.Sets.meaning` with
  `Sugar.Sets.realizes_bind I`, or supply `Sugar.Sets.Realizes D` for a shared
  carrier model. The linker exposes the nominal type `set a`. A certified
  codec converts between this type and the internal predicate `a → bool`.
  Function application to a set and an `IN` restriction over a function both
  fail. The adapter uses the world's existing data and list operators.
* `standard` iterates lists and inline set literals at any element type.
  It builds first-class sets over `bool`, `nat` and their nested lists and
  products. A typed empty set works at any type. Unrestricted quantification
  and `IN` over a set variable require `bool` or a product of Booleans,
  since a characteristic predicate carries no enumeration of its members.
  `logical` adds full quantification and equality at arbitrary types. It is
  noncomputable. Both preserve the linked definition of ordinary Boolean calls.
  Jointly inferable lists can use the native rules, including generalization of
  `[]`. A later element can constrain an earlier empty or overloaded element.
  In a [cons chain][cons], `Adapter.consHint` offers a type only
  when the lexical binding and installed scheme identify `List.(::)`,
  the ordinary resolver needs help and the proposed grouping is
  unambiguous. The checker then elaborates the original expression.
  For grouped inputs, [`Grouping.cons_iff`][grouping] equates the
  grouping of cons with that of the scoped operator application.
  [`synthGroup_cons_agreement`][keyproof] proves that every successful
  check, with any hook, has such a key at the inferred carrier and
  agrees with any requested key. This rule also covers a rebound
  operator with different argument types. Unambiguous carriers have
  a unique result key. For an ambiguous result, neither an empty tail
  nor the requested key alone establishes the grouping of the application.
  With a scoped cons declaration and a ground natural numeral instance,
  [`Chain.linked_ok`][backend] proves linking of the original unsigned
  test 8 in a three-file Standard development. [`Chain.test8_eq`][logicalthms]
  proves the value `[1,2,3,4,5]` in either selection. The proof uses
  the scalar conversion law for each imported numeral.
* `Profile.resolver` supplies the pattern resolver. The default supports
  built-in patterns and rejects constructors without a certified view.
  A combined policy can fix extra constructor evidence in `Profile.views`.
  Its `hooks` provider can populate `Kit.views?` and the shared pattern
  observations alongside the ordinary `worldKit` inclusions.
  `Profile.hints` can supply monotypes by name and location. The
  [inference pass][hints] reserves a variable for each whole domain element
  or action payload in source order. Tuple, alias, list and constructor
  patterns relate component types to that variable. Record
  patterns, projections and literals share the [selector lookup][selectors]
  and lexical path resolution in `Profile.records?`.
  `FieldSignature.specializes` identifies the canonical slot and its
  type under every substitution. The hint pass instantiates a fresh
  selector type at each occurrence. The fields of one pattern constrain
  the same record. Aliases inside a field type keep their declaration-time
  meaning. When record hints are available, the pass also visits
  explicit matches. Each arm starts with the enclosing names and adds
  the bindings of its own pattern. All arms constrain the same
  scrutinee and result. Only the accumulated constraints cross arms.
  The pattern resolver and child checker still check each use.
  A [three-file regression](../../../Silmaril/Logic/Lem/Standard/LocalMatch/RecordTests.lean)
  uses the unsigned [PPC register read](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefInstructionSemantics.lem#L102-L112)
  with small local types and a one-cell map. On both targets, kernel
  conversion checks the exported arrow, saved body, three obligations,
  and strict rejection for missing coverage. The test opts into
  [partial matches](lem-patterns.md) and runs the client on matching
  inputs. The covered variant also links under the strict policy.
  [`Expr.quant_field_iff`][finite] proves that, for
  either quantifier and any domain, a restriction on one field tests
  the payload pattern against the getter. Other fields impose no
  conditions. Domains are resolved in successive scopes.
  Constraints from nested quantifiers and
  comprehensions can determine outer types without exporting inner names.
  When a lambda has no expected type, `Adapter.fieldArrow` can
  infer its argument and result types from field uses. This covers
  local functions such as [PPC's `barriers_sent_to`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefStorageSubsystem.lem#L49-L58)
  and anonymous callbacks.
  This route requires a resolved field, no unsolved type variables
  and unambiguous tuple grouping. A
  [three-file test](../../../Silmaril/Logic/Lem/Standard/LocalMatch/FieldTests.lean)
  proves on both selections that a shadowing local function and a
  partially applied callback agree with the direct projection on
  every record and Boolean argument.
  `Adapter.localHint` also proposes a type for a local collection
  from its uses. The initializer and body are checked in their own
  scopes using the existing `Lowers.letIn` rule. A reserved class method
  or constrained signature can contribute its public type if its
  dictionary scheme agrees with the installed symbol at the resolved
  key. The ordinary child checker still selects and checks the
  dictionaries. Every proposed monotype is checked. This pass leaves
  unsolved variables undetermined.
* Do modules must export a unary type `t`. The default checks `t 'a`
  with the common signature checker in the module's own namespace.
  A custom `Profile.monadType?` must provide the same `TypeIn` evidence.
  `Profile.exports` identifies both published operations and their schemes.
  Inverting the source judgment with `Profile.fromDo` gives that evidence,
  the result type and the ordered `Source.DoOf` derivation. The [file
  regressions][tests] compose the datatype, pattern and sugar components.
  They define list and Maybe monads in source, import them through aliases
  and check that later shadowing cannot change an earlier type expansion.
  Uses in later actions and in the result can determine an earlier
  payload. Each occurrence of a shadowed name has its own slot.

### Tuple grouping in binding forms

A flat triple and a pair with a pair on the right have the same Core
type. [The file adapter][keys] reads the source grouping of each
ambiguous action or restriction before extending the local scope.
It uses the pattern linker's [projections][projects] for the new
names and preserves keys at unchanged older positions. A tuple
pattern with the wrong arity fails even if its body ignores all
the components. A local collection initializer can supply the key
for a later pattern match. [The regressions][groupchecks] check both
prover selections after importing signed flat and nested tuples. The
kernel proves that a block using the imported list monad and a
comprehension over two dependent lists each return both copies of an
arbitrary Boolean triple. Further checks recover a
triple from a constructor argument under a restriction and in a
completed do block.

The input itself can have a unique key even when a fixed record field
or constructor argument contains a triple. The typed pattern identifies
these observations recursively. In that case `Source.Scoped.enter`
receives the binder's position and the plain checker rejects it.
The file checker uses the original field or constructor declaration
through the shared pattern reader. [`Adapter.projectBinders`][keys]
returns a proof for every ambiguous new slot. Its key belongs to the
slot's carrier and satisfies `Pattern.Linker.Keys.Projects` for this
pattern, input key and bound name. An older binding of the same name
cannot supply the key. The tests cover an aliased label, a record under
a constructor, empty domains and conflicting groups in unused branches.

[`Sugar.Standard.comprehensionAgreement`][docheck] proves validity,
agreement with the checked Core type and source grouping at the exact
requested key, for any expression hook. At an ambiguous key,
[`Shape.Grouping.comprehension_element`][grouping] recovers the list
or nominal set constructor, the sequence of scopes and the derivation
at the original element. Each `MEM` or `IN` restriction projects keys
from its own input in the preceding scope. Both branches of a
conditional must agree. An implicit set closes its names once in the outer scope.
Without a key, an unrestricted name can only be skipped when it
cannot expose an older binding. If the reader cannot infer the type
of a restriction, an annotation on its domain can help.

[`Sugar.Standard.doAgreement`][docheck] specializes
`Elaboration.synthGroup_expected` to do blocks. For any expression
hook, a successful check at a requested key proves that the key is
valid, lowers to the checked type and agrees with the original block.
[`Shape.Grouping.do_nil` and `do_cons`][grouping] invert that
evidence for any key whose grouping is ambiguous. The last expression
must have the requested key. The ordinary rules can specialize an
empty list or polymorphic reference at that key. A binder key must come
from the preceding action, its module's instantiated `t` and a projection
through the pattern. If the reader cannot recover an input, it can omit names only
when none would expose an older local, value or module. The term
checker still checks that action and resolves the pattern. A declaration
or an annotation on the action can disambiguate missing input types.
An ambiguous domain, an unsupported projection or an unrecognized
final expression can still lack evidence.

A comprehension or a do block can itself supply the next domain or
action. The grouping reader uses the [same type constraints][constraints]
as the sugar checker to propose a carrier for these nested inputs.
Slot zero must have a determined type. The proposal supplies no key.
The reader checks the original input and projects each new slot before
reading the next input. A nested do block contributes constraints from
its module's unary type. The term checker still requires the actual
`return` and `bind` declarations.

In the final scope, `Source.Scoped.result` passes the requested element
key to each list or set element and the whole action key to the final
do expression. Guards and earlier inputs keep their own types. For a
finite `IN` display, `Source.Scoped.display` can use that display's
own set annotation. A tuple component can use an enclosing key of
the same arity. Either branch of an `if` can supply the key for an
empty list in the other. If both are empty, they need a key from
context when their element type has ambiguous grouping.

[`Shape.Grouping.ite_iff`][grouping] states that both branches
have the common key, regardless of the condition. For any hook,
[`Sugar.Standard.setAgreement`][docheck] takes a successful check
at a requested nominal set key. It proves the validity of the item
key, identifies the checked carrier and recovers that grouping at
every original item. The [kernel examples][groupchecks] prove that
`gather keep p` returns `[([], p)]` when `keep` holds and `[]`
otherwise, for every Boolean triple `p`. The inner action shadows
a pair with a flat triple. A second checked export is the singleton
set containing the two empty lists `[[]; []]`. Its membership test
is executable even though unrestricted quantification over its
element type requires a full interpretation.

[`MaybeBlock.grouped`][maybe] proves the flat grouping of the original
fifth block. The kernel checks the entire ascription. The last
expression receives the original expected type unchanged.

### Unsigned functions

[`Sugar.Adapter.proposeBinding`][hints] collects equations for the
formals, successive inputs and final body of a do block, quantifier or
bare comprehension. It also generalizes a bare empty set. If a child
of a closed comprehension needs a hook outside the collector and the
solver leaves a type variable, ordinary synthesis gets the original
expression. Each input sees the preceding bindings. A do
action has the module's instantiated type, and the last expression
must already have that monadic type. Generalization numbers only the
variables of the exported arrow. The solver proposes a type, and the
[linker](lem-elaboration.md) checks the entire original body at rigid
parameters. Unresolved internal variables can still prevent checking.
There is no principality claim for these mixed expressions.

When a do block or quantifier contains annotations, the monomorphic
checker gets the first try. The proposal route requires that every
annotation form with both parameter contexts empty. It cannot supply a
grouping for an ambiguous scheme. The [regressions][groupchecks] check
an empty polymorphic list at two distinct instances, dependent inputs,
and rejection of invalid substitutions, shadowing and open lengths.
The pinned replay infers the formal parameters of `do_notation` test 6,
`basic_exprs` test 62 and `exps` test 71.

### Certifying a logical file

[`Standard.linkSources`][unified] accepts an optional family `q` of
predicate models. Each `q D` carries a proof of agreement with full
universal quantification. Use `some Standard.fullPredicates` for the
classical interpretation. Keep `q` abstract while checking a file to
avoid evaluating a noncomputable quantifier.

The [examples][logical] use `lem_files%` for a certified parse,
[`Shallow.Parsed.standardWith`][shallow] with a kernel reduction of the AST
checker, and `Shallow.Parsed.resume` for a client importing the first
file. [`linked_ok` and `continued_ok`][logicalthms] prove success of
both text entry points for either prover selection and every such
`q`. The same interpretation persists across the import. The proofs
of the linked values use the model's law.

```lean
import Silmaril.Logic.Lem.Sugar.Standard.Logical.Thms
open Silmaril.Logic.Lem

example : (Sugar.Standard.Logical.yes .hol (.inl rfl) Standard.fullPredicates).Holds :=
  Sugar.Standard.Logical.proved .hol (.inl rfl) Standard.fullPredicates
```

* `covers_spec` identifies the imported polymorphic relation with
  `∀ x, ∃ y, r x y = true` on arbitrary pointed carriers. `inside_spec`
  identifies the universal over an implicit natural set with
  `∀ n, p n = true → f n = true`.
* `targets` proves validity of the positive assertion and refutes
  validity of the negative assertion in both target rooms pinned to
  this development, for every HOL4 supply.
* `Rows.graph_spec` characterizes every pair in the comprehension below.
  Membership requires a row `(true,a,b)`, a first component equal
  extensionally to `{a;b}`, and a second component equal to `a` or
  `b` satisfying `p`. `Rows.bound_spec` requires `p` at both numbers
  in each matching row. Neither theorem requires distinct rows or
  distinct numbers. The first pattern can fail, the second range
  depends on the matched numbers and the third uses the bound set.

```text
let graph (p:nat -> bool) (rows:list (bool * nat * nat)) =
  { (m,n) | forall ((true,a,b) MEM rows) (m IN {{a;b}}) (n IN m) | p n }
```

With OCaml, ocamlbuild, findlib and Zarith installed, run
`python3 -B tests/lem/sugar.py --reference`. It builds the pinned Lem
compiler and checks that the HOL4 and Isabelle printers make membership
of `(true,a,b)` a premise of the universal. It also compiles and runs
the OCaml output. In that run, `test30` contains exactly the four
pairs `({1;2},1)`, `({1;2},2)`, `({3;4},3)` and `({3;4},4)`.
`test38` is false, and all six Maybe results agree with the replay.

The [OCaml quantifier expansion][iteration] passes the pattern directly
to the iterator. For the first row `(false,7,8)` the generated
comprehension skips the row, but the generated universal raises
`Match_failure`. The reference test checks that distinction. Expect
partial-match warnings from OCaml for the universal and the fifth do
block and its modified copy. The logical value theorems concern the two
prover selections. The `--reference` option alone does not invoke either external prover.

### Native collection equations

With a built [HOL4 checkout][holpin] and Isabelle2026 (`096842708b28`)
on `PATH`, run either or both kernel checks.

```sh
python3 -B tests/lem/sugar.py --hol4 /path/to/HOL --isabelle
```

Each option includes the reference replay. The [HOL4][holproducts] and
[Isabelle][isaproducts] theories import the printer output for the
selected definitions with the unused `Pervasives_extra` import removed.
Both kernels prove the implicit and empty sets, the ordered projection
and the singleton result of test 66. HOL4 also proves the two explicit
unrestricted comprehensions and the product law on all sets and lists.

Both printers accept the isolated unsigned test 58. Isabelle inserts
an argument of type `'a itself`. The kernel proves `test58 TYPE('a)`.
HOL4 refuses the nullary definition with the extra RHS type variable.
The replay checks that refusal separately.

At this pin the Isabelle emitter rejects tests 49 and 50 after type
checking. It translates test 51 to `Finite_Set.fold`. The Isabelle theorem
`agrees_iff` proves that this result is the Cartesian product precisely
when the set is finite or the list is empty. For the infinite set of all
naturals and the singleton list `[True]`, it omits `(0, True)`. Thus the
two logical source selections in Lean do not imply that the native
printers agree on unrestricted inputs.

The [HOL4 do replay][holcases] keeps every emitted equation. It also
names the isolated theory `m` to resolve the local module references
`m$return` and `m$bind`. The kernel proves the five closed values and
the sixth equation for every function and input. The chosen input to
the one-arm case is 1. The proof needs no value for a missing arm.
The Isabelle printer leaves `do M` in the text. The replay first checks
that the isolated theory fails to parse under `Main`. It then imports
[test syntax][isado] and names the theory `M`. Each action calls the
declared `M.bind` with a native one-arm case over the argument. The
[Isabelle kernel check][isacases] proves the same six results. All
equations remain unchanged. These results depend on the supplied syntax
translation.

### Refutable do patterns

Lem's [do expansion][do] constructs a continuation with a pattern
parameter. In the pinned [target passes][targets], HOL4 expands the
last continuation in `test5` to a case with just the `SUC 0` arm.
The Isabelle printer retains the do block. Neither supplies a monadic
failure operation. The reference test checks both translations. It also
imports the original module into a second file and changes the pattern
from 1 to 2. Calling the modified block raises `Match_failure` in
generated OCaml. Both kernel checks use that same modified file.
HOL4 proves `missed () = ARB`. With the test syntax, Isabelle proves
`missed () = undefined`. The type in both cases is the **option of a
triple**. Neither theorem identifies the result with `Nothing`. Isabelle
also checks that an earlier `None` skips the partial continuation.

Restrictions use membership of the
pattern instance. In a universal the membership premise implies the
body. In an existential it is conjoined with the body. A list
comprehension keeps the accumulator on a pattern miss.

The default linker requires coverage of each do pattern. To interpret an
incomplete case in a total model, import [`Sugar.Standard.Defs`][case]
and pass `(Sugar.Standard.cases p choose).hooks` to
`Elaboration.linkFilesWith` for a `Standard.Prepared` plan `p`.
`choose` supplies one value at each pointed carrier. The only extra
symbol has scheme `forall 'a. 'a`. It has no source name and is
instantiated at the **whole monadic result type**. The original bind
decides whether to observe the continuation. The component retains the
standard rule predicates, constructor views and typed imports.
`Sugar.Standard.governed` proves that the same inversion theorem applies.

[`Expr.bindCase_of_support`][finite] gives agreement with any
continuation satisfying the body on matches, if the actual bind on
this action observes only those inputs. When bind selects one input,
`Expr.bindCase_hit` and `Expr.bindCase_miss` characterize both cases.
Without a support or selection hypothesis, `Expr.lower_iff` specifies
the entire continuation including every mismatch. No monad laws are
needed.

[`MaybeBlock.verified`][maybe] checks the original ascribed body of
`test5` with imported option operations and ground natural literals.
It proves the triple for **every** `choose`. `MaybeBlock.onMismatch`
proves that a separate reached Boolean mismatch yields the supplied
option. The replay compares the kernel fixture with the pinned source
and checks the module's own bind and return through Standard. It checks
rejection without a completion, then changes `1 <-` to `2 <-` and
observes the carrier point chosen for that run. These checks do not
assign a specific value to an unspecified external prover case.

[`MaybeBlock.Sixth.scheme` and `Sixth.equation`][maybe] certify
the original unsigned sixth definition under the same imported option
operations with natural addition. The two inferred parameters are
`f : nat -> maybe nat` and `x : nat`. For every `f`, `x` and completion,
the first action is `f x`. If it gives `Just a`, the next is `f (a + 4)`.
If that gives `Just b`, the result is `f (a + b)`. Either preceding
failure returns `Nothing`. This proof is in the smaller typed import
environment. The replay also exercises the source module's own
definitions of `M.return` and `M.bind` with both test and full imports.

## Correctness across files

The [source rules][rules] require each child in its actual lexical context.
`Sugar.Adapter.Used` records its syntax, ordered names, types and term.
`Checked.meaning` proves that all those premises have linker derivations
and that the term's entire evaluation graph agrees with `Expr.Denotes`.
The rule-level version is `Step.meaning`. Neither theorem assumes the
adapter returns a particular result.

For sets, comprehensions, quantifiers and do, `Sugar.Adapter.origin`
inverts any ordinary `Elaboration.Lowers` derivation under the standalone
policy with any primitive basis. `origin_of_governed` gives the same result
for a combined policy that admits only sugar steps on those four forms.
Import `Silmaril.Logic.Lem.Sugar.Adapter.Composition.Thms` for
[`Governed.withPatterns`][composition], which proves this condition for
the datatype, pattern and sugar components used by the do regressions.
`Governed.union` composes these proofs. Inversion recovers the original
world, value relation and premises in the final world. `Meaning.transport` gives the
same graph after any checked world extension, both in the designated
runtime and in its induced sorted HOL model. See the [theorem headers][thms].

An inline `IN {e₁; …; eₙ}` checks each element in the preceding scope.
`Source.SetDisplay` permits parentheses, blocks and matching ascriptions.
Each occurrence contributes its checked term. `Domain.finite` specifies
membership by existence of such a term with the requested value. Its fold
needs neither equality nor enumeration of the entire type.
[`Expr.quant_finite_iff` and `Expr.image_finite_iff`][finite] identify the
results with the independent quantifier and image rules on a characteristic
set whenever that interpretation is available. They allow duplicate input
values, failed patterns, arbitrary guards and dependent inner domains.

### Reading the original expression

Import [`Sugar.Source.Meaning.Standard`](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Standard.lean)
to read a saved definition with the [term-guided reader](lem-expression-reader.md).
For a linked development `d`, a public `path`, a declaration signature
`sig` and a depth limit `fuel`, the following combines sugar with ordered
pattern cases and vectors. Open `Reconstruction.Expression` and import
`Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms`.

```lean
let b := d.development
let more := Read.Mixed.standard d
let prop := fun ns =>
  (Sugar.Source.Meaning.standard d.prepared (.refl _) b.world
    b.files.extension.rules_eq b.files.extension.types_eq ns sig.params).sum
    (Read.Mixed.proposer more sig.params ns fuel)
Read.definition? b path sig _ _ (fun ns => (prop ns).step) fuel
```

The certificate retains the original located RHS, declaration scope,
canonical key and exact saved term. For one expression,
[`propose w cfg`](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Read.lean)
splits the expansion into typed child occurrences, then checks the
entire re-emission with `Read.same?`. The common reader checks each
child, even in an unselected branch. Ordinary list rules take precedence.
Calling the proposer directly gives one aggregate node with all the
written elements in order.

For a plain Standard link, [`Read.Combined.public?`](lem-expression-reader.md)
includes sugar by default. The [whole-import trial](#checking-the-original-imports)
assembles the required readers under a larger policy with an optional
completion.

The [form indices](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Defs.lean)
retain the patterns, source wrappers and written binder list.
`setBinders` supplies implicit names from the element in the original
scope. A restriction or action sees the preceding scope. Only the tail
sees the pattern's new slots. Queries require distinct introduced names.
A later do line may shadow an earlier name.

The [direct interpretation](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Value.lean)
takes open child functions. It can apply them in different environments.
Lists preserve order and multiplicity. Sets use membership and existential
images. Comprehensions discard nonmatches. Universal and existential
quantifiers range over matching assignments only. A do block applies the
resolved bind, with its actual type argument order, to the action and
continuation. A refutable do pattern requires an explicitly selected
polymorphic completion at the whole result type. A selected miss is
distinct from a monadic short circuit. No bind or return laws are assumed.

The [composition theorems](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Thms.lean)
separate three obligations.

* `form_iff` identifies the original `Source.From` rule when its child
  judgment selects exactly the indicated holes. `licensed` requires the
  installed policy to include the sugar rules and the configuration to
  come from the indicated kit and namespace.
* `realizes` proves equality of open functions under the operation laws
  carried by the configuration and tag. These include standard data and
  lists, the set codec where used, exact equality or quantification at
  the requested types, and the resolver's test and selector laws.
  `realizesAt` reindexes along an equality of carrier tables.
  `Licensed.sum` and `Realizes.sum` permit arbitrary mixed children.
* `observed` recovers one tag and the exact emission from an actual
  `Adapter.Step`. `installed` gives the same direct reading at every
  assignment after a symbol map when the reduct agrees with the original
  runtime and each child is the mapped premise. A checked world extension
  supplies that model equality.

Recovery from a step is existential. The executable proposer recognizes
the checker's specific macros and requires successful symbol comparisons.
It may decline other certified operations, opaque symbols or undetermined
monad parameters. It checks Core types and lexical slots. Source tuple
grouping checks remain with the enclosing file checker. Full predicates
come from the selected link or an explicit inclusion. Their values are
never run by the reader.

The [kernel example](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Example.lean)
reads a polymorphic universal quantifier with a tuple match through an
imported alias while the predicate model is abstract. For any pointed
carrier it proves the predicate specification of the export and both
induced target readings. The [regressions](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Tests.lean)
exercise both selections, all forms, mixed pattern and vector children,
shadowing, changed projections and optional do completion.

#### Captured tuple types in signed queries

A triple and a pair whose second component is a pair have the same
Core carrier. A guard can still need the difference to select a
dictionary or to reconstruct an inlined application. For a linked
build `b`, use the optional
[Whole reader](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Signed/Read.lean)
with the original jobs and the file to which the completion grant applies.

```lean
let R := Sugar.Source.Meaning.Signed.reader p inc b.files.jobs file
  install hooks grant miss
```

The ordinary scoped reader gets the first attempt. A retry requires
one signed job matching the closed source node, parameter names and
result type. The signature key must agree in the job and the reader's
namespace. [`Path`](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Signed/Defs.lean)
traces leading simple parameters, local initializers and the domains of
comprehensions and quantifiers. An unrestricted binder gets a new
slot with no inferred grouping. A restricted pattern gets its keys
from the preceding input. `Focus.keys_heq` proves preservation of
the full ordered key environment at the operand. Unsupported paths,
incomplete projections and mismatching names or carriers stop the retry.

The indexed class reader checks each original operand, the grouped
specialization and the entire selected factory forest. For a marked
inline application the keys only guide re-elaboration. Both routes
must reproduce the issued Core term and recursively read the children.
The [interpretation theorems](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Signed/Thms.lean)
establish lowering and equality to the independent source tree.
`call_realizes` works in any model with the standard Data operations.
`denotes` interprets the public definition at the linked runtime,
where selected inline bodies agree with their symbols. No new
installation, primitive equation or permission for partial patterns
is introduced.

On [the original Cmm file](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L330-L373)
with all 17 imports and its parameter-only grant, the retry reads
`statically_satisfied`, `observable_filter`, `behaviour`,
`rf_observable_filter` and `rf_behaviour`. The ordinary pattern reader
already reads `each_empty`. The trial covered all 156 HOL4 and 158
Isabelle ordinary definition jobs. It did not check installation
coverage or prove the Cmm claims. The pinned compiler type-checks
both selections and stops Isabelle emission at an unrestricted set
comprehension on [line 142](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L142).

The [kernel fixture](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Signed/Tests.lean)
proves opposite results for the triple and nested pair on every input
set. Executable checks reject exchanged dictionaries, changed branches
and an older slot with the same name and carrier under both selections.

#### Interpreting the same tree in another model

`valueIn cfg N δ` interprets child values, the named bind and any
licensed do completion in `N`. It keeps the original pattern relation
and the nominal set carrier. `realizesIn` requires the same type table,
standard data and list operations at the two library embeddings, and
agreement at `δ` on the [fixed operations](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Operations.lean)
of each encountered tag. `realizesInAt` transports this rule along a
proof of type table equality. A different interpretation of a constructor
in a pattern would require its own justification.

The operations act on variables in their actual contexts. For example,
a partial match tests its input and feeds extracted values to a variable
standing for the curried continuation. A total do binder needs only the
latter operation. A set image uses the set codec and singleton test.
A finite `IN` display needs no full quantifier. These checks do not
compare the emitted body or the child results across models.

[`agrees_of_refs`](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/Reinterpret.lean)
reduces operation agreement to the referenced symbol instances. For
a decidable predicate `P`, compose `(restrict P (propose w cfg)).sum other`
with any other proposer. The filter checks `P` on those instances without
evaluating either model. `licensed_onRefs` retains the original license.
`realizes_of_refs` requires agreement wherever `P` holds.
`inputsOf` expands a reference through the definition history down to
the initial inputs and installed primitives. `same_of_inputs` proves agreement from
equality at those residual instances and `δ` when both models satisfy
the history, even under different
primitive contracts. The check is sufficient and may be conservative.

The [two-model example](../../../Silmaril/Logic/Lem/Sugar/Source/Meaning/ReinterpretTests.lean)
links a list monad with reversed bind parameters and reads two saved
definitions on both selections. It rejects a filter denying every
reference. Under a free input contract, changing the licensed miss at
`list bool` to `xs` and restoring the definitions yields `xs ++ [false]`.
The following set comprehension uses that list and an existential guard.
It contains `true` precisely when `xs` does. Both `[]` and `[true]`
are witnessed. A contract pinning the completion to the designated
point excludes the second choice. The example assigns no default
result to a failed native Lem match.

```sh
m=Silmaril.Logic.Lem.Sugar.Source.Meaning
make check CHECK_TARGETS="+$m.Tests +$m.Example +$m.Signed.Tests +$m.ReinterpretTests"
```

## Single-expression API

* `Sugar.Source.handles` identifies the supported forms. `Source.synth`
  accepts an optional result hint. `Source.synthWith` also accepts a list
  of optional input monotypes in binder order. `Source.check` enforces
  the result type. All return a derivation of `Source.From`, whose rules
  are independent of the hints.
* `Sugar.lower` returns a typed term with `Source.Implements`. Its witness
  connects the original syntax and the independent value relation.
* `Source.linkedRecur` adapts the recursive linker callback to nearest-first
  pattern locals, retaining the lowering derivation at each child. The
  source rules are parameterized by that child judgment. `Source.lookupMonad`
  resolves the module and its values using a supplied unary type table.
* `Expr.lower_iff` relates Core evaluation to `Expr.Denotes` at **every**
  parameter assignment and environment. `Expr.recheck_iff` characterizes
  reconstruction through rank-one inference after erasing type arguments.
  `Expr.hol_eval_iff`, `Expr.represents_eval_iff` and `Expr.isabelle_eval_iff`
  transfer the graph to the existing induced interpretations. The latter
  two use the respective layout and environment correspondences.

## Semantics and scope

The reference is [Lem at 3802cb04b53d][lem]. The [expression checker][check],
[binder checker][binders] and [implicit name collector][names] distinguish
the following forms.

| Source | Meaning in the total logical model |
| --- | --- |
| `[x; y]` | A list in written order, including duplicates. |
| `{x; y}` | The Boolean predicate true precisely at either value. |
| `[e \| forall (p MEM xs) … \| g]` | Nested right folds, first binder outermost. Every occurrence contributes an ordered segment, empty on a pattern miss or false guard. |
| `{e \| forall … \| g}` | Existential image over all matching assignments satisfying the guard. Ranges may mix `IN`, `MEM` and unrestricted names. |
| `{e \| g}` | Bind distinct unshadowed syntactic candidates from **e** in lexical order. Predicate-only names cannot introduce bindings. A nested implicit set has its own names. |
| `forall … . p`, `exists … . p` | All or some matching assignments satisfy the body. Empty ranges and failed matches use true for the universal and false for the existential. |
| `do M p <- a; … in r end` | Apply `M.bind` to each action and the continuation over its pattern names. Return the last monadic expression unchanged. |
| Standard [Bool calls][bool] | Saturated `not`, `&&`, `\|\|`, `-->`, `<->` and `xor` lower to conditionals when their resolved identities belong to the standard module. |

A restriction or action sees earlier bindings and the enclosing scope. The
element and guard see all bindings. Duplicate names within a quantifier or
comprehension are errors. Successive do lines may shadow names. List
comprehensions require explicit `MEM` binders. See the reference
[fold][fold], [restriction][restr] and [do][do] translations, and the
[dependent collections][collections] and [monad examples][blocks].

## PPC Utils

The [replay](../../../tests/lem/ppc_utils.py) links the unchanged
[MachineDefUtils](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem)
and all 28 compiler-selected library files on both prover selections.
It uses the mathematical profile, the [shared supplements](../../../tests/lem/standard/Supplements.lean)
and explicit partial matches. No printed signature or custom type guide
enters the link. A separate parse of the compiler environment checks
the 34 public value schemes, including class identities and their
ordered parameters. The OCaml printer supplies a second check of all
27 dictionary prefixes. The recursion adapter installs `fix` as a
[bounded loop](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Thms.lean).
The other 33 exports have saved bodies. A subsequent file instantiates
the seven set helpers, including `immediate_predecessors` on
`bool * nat`. The replay rechecks filter, image, closure and its
specialization after this import.

The [class proposals](lem-classes.md) retain `SetType` on the projected
element. For a guarded image, `Restriction.GuardedImage.codomain?`
finds the unary and nullary constructors in scope. Both matches must
inspect the same local application. The input and projected types can
differ. The original expression goes through the selected pattern
checker, which refuses the uncovered projection in strict mode.
A class with no active methods still needs an instance at a concrete
use site.

The filter and image [certificates](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Defs.lean)
require an exact class note, public key, type and comparison with the
saved code. Their [laws](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Thms.lean)
also cover the induced HOL4 and Isabelle readings.

- `PPC.Verified.mem` characterizes `set_filter f xs` on a finite
  input by membership in `xs` and `f y = true`. The proof uses
  the actual `Set_helpers.fold` and `Set.insert` installations.
  `imports` and `orderedImports` establish the catalogue hypothesis
  for the two supplemented policies. For infinite inputs the export
  equation retains the configured off-domain fold.
- `PPC.Guarded.Verified.exported` identifies `set_option_map` with
  the guarded image at every dictionary argument. By `Guarded.Verified.mem`,
  the result in the final model contains `y` exactly when some input
  maps to the allocated `Just y`.
  The logical image needs no finite-input premise.

### Why the partial projection succeeds

At [lines 37–39](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L37-L39)
both matches inspect `f x` in the same environment. The guard tests
`Just _` and the projection binds the corresponding payload. The
[first-row laws](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Guarded/Thms.lean)
make the domain of the projection explicit.

- `Guarded.projection_iff` characterizes row zero by equality to the
  allocated `Just y`. `guard_iff_hit` proves that the guard accepts
  exactly when that row wins with the projected value.
- `project_on_guard` allows any miss value, even one depending on
  the environment, provided successful rows obey ordered match
  semantics. On accepted inputs the result is unchanged.
- `projection_run` gives the partial observation for every fallback
  term. It returns `some` of the payload for an accepted input and
  `none` otherwise, even if the payload equals the default value.
- `Guarded.Verified.mem_first` characterizes membership at the
  checked public symbol by a winning projection at an input member,
  for every type assignment and dictionary. It uses the existing
  comparison with the saved body.

This argument does not make the one-row match exhaustive. In a Whole
reading the inferred `SetType` requirement makes this declaration an
installation job. Pass the same match-only grant to the
[class installer](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Scoped.lean)
for the permitted issuing file, including when Utils is imported. The
ordinary expression reader delegates installations to its bundle.

```lean
let extra := Classes.Reconstruction.Whole.Scoped.install p inc file hooks grant
let B := common.union (Reconstruction.Whole.Bundle.ofInstall extra)
```

The [kernel tests](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/GuardTests.lean)
use the inferred qualification. Without the grant or with a different
issuing filename, the same installation declines. The strict linker
still refuses the uncovered projection.

### Downward closure and the original declaration sites

The [downward closure checker](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Defs.lean)
starts at the public symbol and the ordered class note. It compares the
saved term with [typed code](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Terms.lean)
using beta reduction and certified expansion of dependencies. It keeps
the calls to the checked operators intact. There are two distinct orders
for a relation on types A and B. The unsigned `immediate_predecessors`
takes Eq A, Eq B, SetType A, SetType B. The signed `Relation.inRel`
takes SetType A, SetType B, Eq A, Eq B. The pair instance supplies
membership on pairs. At the homogeneous call in `down_closure`, both
type arguments coincide. Its inner variable `x` denotes an element of
the current set and shadows the seed.

The [source check](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Source.lean)
uses `CrossTarget.Scheduled` on eight original declarations. It
rechecks each RHS with the lexical scope and instance table at its
installation and checks the exact stored syntax before expansion.
`Original.denotes` uses independent selected dictionary semantics on
direct readings (domain, range, subset). On mixed readings (closure,
predecessors, inRel, filter and guarded image), it relates the result at
every dictionary environment to the checked source child. `Source.eval_eq`
transfers laws between that original reading and the same canonical
export. It does not require later factories to resolve a fresh use
identically. `Source.mem` and `Source.image_eq` specialize this transfer.

[Source.denotation and Verified.denotation](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Denotation.lean)
apply [Standard.Denotation.qualified](../../../Silmaril/Logic/Lem/Standard/Denotation/Thms.lean)
to these jobs. One source reading agrees with the actual export in
**every admitted model with standard data**. In the designated runtime,
the closure's source judgment holds of a function precisely when it
returns the specified bounded predecessor set for every relation and
seed. The dictionary environment supplies Eq at slot zero and SetType
at slot one. Injectivity of the set representation gives the converse.
The concrete set law depends on the installed collection and predicate
interpretations. Standard data alone gives agreement with the symbol,
without fixing those interpretations in other models.

For the ninth site, `Fix.realized` recovers the certified recursive
arms and their source and target equations. Its premise is that the
policy governs this recursive declaration. Standard supplies
`governsRecursion`, the ordered supplement preserves it by
`Scheduled.governs_collections`, and `Down.governs` handles the partial
match and unfoldr supplements for the name `fix`.
[Iteration.retained?](../../../Silmaril/Logic/Lem/Recursion/Iteration/Retained.lean)
recovers the typed stop and update terms and their equation through
subsequent installations. The checker compares them to the calls
`f X subset X` and `f X union X` using the installed subset alias and
union. `Fix.symbol` identifies the scheduled symbol by lookup.
`Fix.bounded` and `Dependencies.fix_eq` identify both its original and
final results with repeated addition of consequences, even for a
nonmonotone transformer. Budget exhaustion alone gives no stopping proof.

The [closure laws](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Thms.lean)
use the same catalogue hypotheses as the filter. Write `R` for the
decoded relation and `D` for the union of its domain and range.

- `Dependencies.domain_eq`, `range_eq`, `edge_iff` and `pred_mem`
  recover the projections and edge test on arbitrary types and sets.
  No Eq method law is required by these logical set operations.
- `Verified.exported` starts at `{x}` and adds incoming neighbors for
  the installed size of `D`. `bounds` gives seed inclusion and path
  soundness on every input. By `exact_iff`, the result contains all
  predecessors along paths exactly when it is closed under incoming edges.
- If `D` is finite, `budget_eq` gives its cardinality. Each strict
  increase adds a new element of `D`. By `least_eq` and `mem`, the
  export contains exactly the vertices with a path **to** `x`, including
  the path of length zero. The seed can lie outside `D`. `nested` characterizes
  inclusion of two closures and `targets` covers both induced readings.
- On the infinite chain with edges from `i+1` to `i`, `chain_miss`
  exhibits a reachable vertex omitted at zero for **every** size fallback.
  The witness is one more than the actual budget.

[Consumer.applies](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Consumer.lean)
recovers the two dictionary terms in a later monomorphic call, including
their environment. `Consumer.bool_mem` needs no cardinality premise.

### Checks and native semantics

The kernel checks reduced imports, a two-edge path and rejection of a
reversed stopping test, seed capture, swapped SetType arguments, exchanged
filter branches, a dictionary-free image and a client with a missing instance. The replay
compares the two aliases and three unsigned Utils declarations of the
[closure fixture](../../../Silmaril/Logic/Lem/Sugar/Examples/PPC/Down/Tests.lean)
with the pin. The intact link runs the typed checker without running
mathematical operations. The kernel does not reduce the entire import
closure. The [OCaml test](../../../tests/lem/partial/observations.ml)
checks 256 filters, 1,296 guarded images, and the predecessors and
closure of four seeds on all 512 directed graphs on three vertices.
The fourth seed is isolated.

With `--hol4 "$HOLDIR" --isabelle`, the replay checks eight emitted
definitions in isolated theories. It supplies the native relation type
abbreviation and proves termination of the emitted countdown by the
decreasing natural argument. The native checks reject oracle dependencies
and exclude the other declarations of the generated theories.

| Operation | [HOL4](../../../tests/lem/sugar/downScript.sml) | [Isabelle](../../../tests/lem/sugar/Down.thy) |
| --- | --- | --- |
| Filter and restriction | Membership for finite input | Membership for finite input, empty filter on infinite input |
| Guarded image | [Arbitrary input](../../../tests/lem/sugar/utilsScript.sml) | [Finite input](../../../tests/lem/sugar/Utils.thy), empty on infinite input |
| Immediate predecessors | Arbitrary relation | Exact on finite domain, empty on infinite domain |
| Downward closure | Exact for finite endpoints, misses a path on the infinite chain | Exact for finite endpoints, only the seed on infinite endpoints |

In particular, `Guarded.Verified.all_naturals` includes zero when
mapping `Just` over all naturals. The native Isabelle fold omits zero.
On all pairs of naturals HOL4 includes one as an immediate predecessor
of zero. Isabelle's fold omits it. These failures prevent an unrestricted
identification of the induced readings with the native definitions.

```sh
L=Silmaril.Logic.Lem
P=$L.Sugar.Examples.PPC
make check CHECK_TARGETS="+$L.Classes.Adapter.RestrictionTests +$L.Elaboration.Resolve.Restriction.Thms +$P.Tests +$P.GuardTests +$P.Down.Tests +$P.Down.Source +$P.Down.Consumer"
python3 -B tests/lem/ppc_utils.py
python3 -B tests/lem/partial_ppc.py --linked
```

## Hypotheses and limits

The model must agree with the linked Core data and list operations. Pattern
tests and selectors carry the existing resolver's laws. The general predicate
representation uses the full universal quantifier from `Indreln.Compile`.
In the full model, equality also follows by quantifying over Boolean predicates.
`EqualityAt` can instead use a certified binary test. The nominal set model
provides natural equality. Booleans have truth tables, products compare
both projections and lists use the existing fold and selectors to compare
successive heads and check both lengths. `eval_singleton` proves the test
at every environment. The [unbounded example][proof] proves
successful parsing and lowering and membership of every natural number.

The single-expression caller supplies the child judgment, name resolution
and type information. Its default predicate representation erases the
distinction between sets and functions. Choose `.nominal` to retain that
distinction, as the file adapter does. Lem's [`SetType`][setclass] has an
element comparison method for OCaml and Coq. These logical rules make
no claim about that method or external instance selection. A selector hint
requires an unsized record. The proposal supplies no tuple keys, so
the proposed scheme must have unambiguous grouping. Grouped fields
need a declared selector key. If the resolver has only an erased
payload type, it needs a unique grouping for that payload. Binder
inference does not infer element types through vector patterns.
An overloaded argument can require an annotation if the result and
the head's scheme leave its type underdetermined. A monad must supply
unary `t` and the full schemes of `return` and `bind`.
The [datatype adapter][types] publishes checked declarations and transparent
aliases for signatures. Both bind parameter orders are checked. An undetermined
payload is rejected. The natural pattern in the replay uses the shared
resolver's natural equality test. This does not simulate Lem's
[overloaded numeric pattern constraints][literals] at other types.

The proofs concern total values in the indicated models. They do not
establish operational behavior of partial functions, compiler equivalence,
or acceptance by every [external backend][targets].

[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1411-L1553
[binders]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1557-L1613
[names]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast_util.ml#L62-L204
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[fold]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L252-L386
[restr]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L677-L722
[iteration]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L450-L474
[do]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L1099-L1115
[targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target_trans.ml
[collections]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L55-L98
[blocks]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/do_notation.lem
[literals]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L915-L921
[case]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Defs.lean
[shallow]: ../../../Silmaril/Logic/Lem/Shallow/Standard.lean
[logical]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Logical/Defs.lean
[logicalthms]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Logical/Thms.lean
[ascription]: ../../../Silmaril/Logic/Lem/Elaboration/Expression/Check.lean
[numericproof]: ../../../Silmaril/Proofs/Logic/Lem/Sugar/Standard/Naturals.lean
[backend]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Logical/Backend.lean
[maybe]: ../../../Silmaril/Logic/Lem/Sugar/MaybeBlock/Thms.lean
[proof]: ../../../Silmaril/Logic/Lem/Sugar/Examples/Thms.lean
[standard]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Standard.lean
[unified]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[constraints]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Constraints.lean
[hints]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Hints.lean
[tests]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Tests.lean
[types]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Defs.lean
[rules]: ../../../Silmaril/Logic/Lem/Sugar/Source/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Thms.lean
[composition]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Composition/Thms.lean
[finite]: ../../../Silmaril/Logic/Lem/Sugar/Thms.lean
[setclass]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L258-L269
[replay]: ../../../tests/lem/sugar.py
[fixture]: ../../../tests/lem/Sugar.lean
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem#L86-L103
[keys]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Keys.lean
[projects]: ../../../Silmaril/Logic/Lem/Elaboration/Shape/Pattern.lean
[groupchecks]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Tests.lean
[grouping]: ../../../Silmaril/Logic/Lem/Elaboration/Shape/Expression.lean
[docheck]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Thms.lean
[pats3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L240-L269
[warn]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/warn.lem#L10-L11
[projected]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem#L106
[selectors]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Signature.lean
[holpin]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[holproducts]: ../../../tests/lem/sugar/productScript.sml
[isaproducts]: ../../../tests/lem/sugar/Product.thy
[holcases]: ../../../tests/lem/sugar/casesScript.sml
[unused]: ../../../Silmaril/Logic/Lem/Sugar/Standard/Logical/Defs.lean
[projectionrule]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Defs.lean
[specializations]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Instances/Thms.lean
[constdomain]: ../../../Silmaril/Logic/Lem/Sugar/Operators/Thms.lean
[checkvars]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L721-L737
[barevars]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1020-L1047
[isado]: ../../../tests/lem/sugar/DoSyntax.thy
[isacases]: ../../../tests/lem/sugar/Cases.thy
[cons]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L34-L36
[keyproof]: ../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean
[whole]: ../../../tests/lem/sugar/Whole.lean
[compiler]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[supplies]: ../../../tests/lem/standard/Supplements.lean
[justlet]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L53
[emptyformal]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L114
