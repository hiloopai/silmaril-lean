# Lem byte strings, display classes and migration aliases

The source is [Lem 3802cb0][pin]. Use [Standard.linkSources][standard]
with either `.hol` or `.isabelle`. The scalar profile supplies
`char` as `UInt8`, `string` as `List UInt8`, both conversion identities
and byte length. The profiles distinguish the Lem types even where the
carriers coincide. These equations concern decoded bytes. Raw UTF-8 text
can have several bytes per character.

## External values

Import [Library.Strings.Linked.Thms][linked]. For each of the following
names the theorem takes a scoped specification job in the linked chain
and its canonical key. It gives a final lookup and the equation at every
assignment. It needs no hypothesis about the result of evaluating the
symbol. Use [Numbers.Op.hol4_iff and isabelle_iff][obs] to evaluate any
typed Boolean observation of that symbol in the corresponding expanded
target model.

| String_extra name | Selection | Equation and domain |
| --- | --- | --- |
| `ord` | both | `linkedOrd`, `ord_bound`. Every character has a code below 256. |
| `chr` | both | `linkedChr`, `chr_ord`, `ord_chr_iff`. Code round-trip holds exactly below 256. |
| `stringFromNat`, `stringFromNatural` | HOL4 | `linkedNat`, `linkedNatural`, `fromNat_eq`, `fromNatural_eq`. Agreement for every unbounded natural number. |

[HOL4's char_BIJ][holchar] uses the subset of numbers below 256.
For larger arguments the executable profile chooses reduction modulo
256 as a total completion. HOL4's computation rule fails above 255.
[Isabelle2026's String theory][isachar] takes bits 0 through 7 in that
order. `char_of_bit` and `of_char_of` give the bit and remainder laws
for **all** inputs.

The [decimal proof][dec] compares the [Lem accumulator][extra] with
HOL4 [REVERSE (MAP HEX (n2l 10 n))][ascii]. The [digit recursion][pos]
emits a zero digit when its input is zero. The Lem helper returns its
accumulator there, so the wrapper supplies the byte 48. Every other
digit has code 48 through 57. `readDecimal` inverts the result with the
existing HOL4 `Numbers.toNum`. Both profiles keep the signed source
bodies, which use the magnitude conversions in Num and prefix byte 45
for negative inputs. Isabelle keeps both unsigned source bodies too.

The [signed display equation][signed] uses these same magnitude and
sign operations. `alphabet` bounds every byte of the unsigned
display. `signed_hol` and `signed_isabelle` give left inverses using
the existing [Num_extra parser equations][parser]. They hold for all
integers and every choice for Isabelle's failed character match.
`signed_injective` follows. These are equations on the byte carrier.
The prover runs below separately check the round-trip for the actual
generated definitions.

The [recursion adapter][ranked] handles the original tail calls
with a changing accumulator. [`Ranked.Digits.nat_eq` and
`natural_eq`][digits] identify the two checked helper exports with
`Strings.digits` on every input and suffix under either selection.
These proofs link the original helper bodies with a short prelude
that names the methods directly. The [recursion replay][digitstest]
executes the helpers with the original Eq and Num instances and
sliced imports. The specialization of the certified zero guard
applies inside the recursion. Ordinary use of the polymorphic Eq
dictionary still needs the full predicate interpretation.

### Linked decimal conversions

[Strings.DecimalDisplay][decimaldisplay] checks the four bindings
under both selections. The [source batches][decimalfiles] use
the two method preludes above, signed numeral instances, explicit
less-than methods and the imported List and String append bodies.
`isa` selects Isabelle when true and HOL4 when false. `big` selects
the `natural` and `integer` pair when true and `nat` and `int`
when false. These four Lem types have unbounded carriers here.

`signed_absent` and `unsigned_selection` check which wrappers
are in the numeric catalogue. The [proof][decimalproof] recovers
the substitution at the helper call in each live unsigned wrapper.
It characterizes the full predicate guard by taking the predicate
that recognizes the input. It also reads the two calls in the
signed body and reduces the negative branch to a minus byte
followed by the display of the absolute value.
[Num's compile message][frominteger] warns about negative inputs
to `naturalFromInteger`. Both selected printers explicitly take
the absolute value.

- `unsigned_eq` and `signed_eq` identify the actual exports in
  these four links. `agreement` equates the selected functions
  on the common carriers.
- `hol4_decimal` and `read_unsigned` give agreement with the
  HOL4 decimal representation and inversion for every natural
  number. `read_signed` gives both parser inverses for every
  integer and every Isabelle failure value.
- `parse_unsigned` and `parse_signed` compose these linked
  displays with **both** [original Num_extra signed parsers][linkedparser].
  Either parser recovers the integer, including for an unsigned
  display of a natural. The HOL4 parser's division and remainder
  parameters at zero are arbitrary. The links share byte strings
  as a carrier and need no common choice on malformed input.
- `unsigned_realized` and `signed_realized` give canonical
  lookup and the assignment equations for [typed observations][obs].

These proofs use a short prelude with explicit methods and no
evaluator for the full quantifier. The mathematical Standard
replay below checks the original class instances with sliced imports.

## Printer obligations and source bodies

The [list policy][sites] checks the exact ordered printer arguments and
the visible scheme. It records the two type printers at the initial
scalar heads, the two distinct theory imports of String_extra and
Show's HOL4 import. Standard also checks the three scalar printer
spellings, including the empty Isabelle backend head applied to `s`.
`Lists.Records.repAt` preserves a live symbol across later imports.
The printer for `stringAppend` belongs to the canonical operator `^`.
Isabelle's `case_list` takes the empty branch, cons branch and input in
that order. HOL4 `SUB` takes the **pair** of string and index.
`Strings.Offset.hol4_iff` and `Strings.Offset.isabelle_iff` give the
agreement conditions below. Neither arbitrary printer text nor a scheme
match proves semantic agreement with a backend library.

- Both prover selections of [stringCompare][extra] always yield `EQ`.
  The ordering assertions are OCaml-only.
- [Show][show] wraps strings in quotes without escaping their contents.
  Its list, pair, option and Boolean instances are ordinary source code.
- [Show_extra][showextra] delegates to the numeric conversions and
  `Set_extra.toList`. Display order depends on that enumeration.
  The relation formatter tests transitivity before pruning edges.
- [Transform][transform] is a migration library. The `tc` printer selects
  the Lem target only. The seven bitwise specifications have no body.
  None of these eight names has a prover interpretation here.

## Pattern declarations

The [two exhaustive families][patterns] name the constructors in source
order. Standard requires the matching family in the current namespace,
the original constructor bodies, their dependencies at definition time
and live schemes at the declaration. A qualified use or re-export
resolves the canonical key. Transform's option patterns reuse the same
datatype tags, payloads and selectors as `Maybe.Nothing` and
`Maybe.Just`.

The [option proofs][option] use Standard on [Maybe's datatype][maybe]
and [Transform's type, aliases and pattern declaration][optionbody].
Only the `Pervasives_extra` facade is reduced to a re-export of Maybe.
`linked_ok` certifies the entire link of that batch under either
selection. `none_eq` and `some_eq` identify both bindings with their
imported constructors at every type assignment. The proof reads the
actual scope where each identifier was checked and identifies its
inferred and checked substitutions with the identity.

`represents` checks the allocated fields and gives a bijection from
Lean's `Option` preserving both constructors. In particular
`none_ne_some` separates the two patterns for every payload.
`none_targets` and `some_targets` prove the typed HOL4 and Isabelle/HOL
equations between the linked globals for any common type substitution
and HOL4 vocabulary. These are comparisons in the models induced by
the linked runtime.

For [String][string] the [pattern kit][kit] uses only the existing
scalar conversions, list operations, pair operations and pattern tests.
`Kit.empty_test` and `Kit.cons_test` prove inversion at every assignment
and environment in any model including those primitives. The
`empty_route` and `cons_route` lemmas justify coverage, including
successive matches on a tail. The fixed observations on the scalar
heads extend the existing datatype coverage table.
[Standard's first-match theorem][firstmatch] applies to the resulting
cases. The checker requires a live `string_case` at the expected type.
It compiles patterns with the verified selectors and never assumes that
an arbitrary replacement body implements case analysis.

For either prover, [Transform.Specifications.linked_ok][specs] checks
the original `num` alias, eight specifications and both Lem-only
printers. The slice needs no additional imports. [`published`][absent]
identifies the complete registry of unavailable names, including
their types and order. Only `tc` quantifies over an element type.
`absent` excludes ordinary and numeric-family implementations of
each of the eight canonical keys throughout that link.

For a larger batch, [`Transform.unavailable`][absent] takes a
successful Standard link under any profile and a type-only
publication in its jobs. It recovers the declaration and checked
type from the original scope and gives the same absence guarantee.

## Equations of parsed source definitions

Import [Library.Strings.Source.Display][display]. The
[source batch][batch] contains the original List append, the scalar
conversion specifications, the String append and constructor bodies,
and the polymorphic case function. The import headers select just
the dependencies of these declarations. The proofs use the library,
recursion, pattern and directive adapters over
`Scalar.types TypeModel.unit`. The second link adds the class adapter,
the original `Show string` instance and a client that resolves `show`.

The only selection hypothesis is `t = .hol ∨ t = .isabelle`.
[The source equations][equations] quantify over arbitrary byte lists.
`append_eq` reduces the actual imported recursion to a fold and proves
its invariant by induction. `case_eq` allows every result type assignment
and both branch arguments. `pattern_agreement` identifies the values of
any verified pattern kit with the parsed empty and cons constructors.
`quote_eq` gives byte 34, the input unchanged, then byte 34.

`append_realized` and `quote_realized` give the actual symbol, final
lookup and assignment law for the two [typed observation theorems][obs].
The observations use the closed Boolean test supplied by the caller
and the expansion of the linked runtime. The HOL4 translation also
takes a name supply. The observation specifications are never installed
over the source definitions. These proofs concern the two specified
links. The following replay exercises the combined Standard policy.

### Options and the payload printer

[`Strings.MaybeDisplay.linked_ok`][maybedisplay] checks
[the original option formatter and its Show instance][show].
The batch uses the existing [Maybe allocation and exhaustive option
view][maybeview], the List and String imports and a polymorphic
client. No default payload is needed to interpret the missing case.

[`display_eq`][maybelaw] reads the two pattern rows. For `Nothing`
the result is exactly `Nothing`. For `Just x` it is `Just (`,
the bytes supplied by the payload printer for `x`, and `)`.
`client_eq` recovers that printer from the Show dictionary.
`hol4_iff` and `isabelle_iff` give the corresponding typed
observations in the two induced models.

`compare_iff` allows different targets, element types and printers.
The displays match exactly when both options are missing or both
are present with equal payload displays. The first byte separates
the two cases. The common prefix and suffix cancel even if a
payload contains parentheses or arbitrary non-text bytes.
Both prover tests check the same criterion on their generated
dictionaries as `maybe_display_iff`.

### Pairs with different element types

[`Strings.PairDisplay.linked_ok`][pairlink] certifies a continuation
of the same List and String imports with the original pair formatter
and Show instances for pairs, strings and Booleans. Two clients
ask for `show` at `string * bool` and `bool * string`.

[`display_eq`][pairs] gives the exact punctuation and both calls to
the formatters at every assignment of the two element types.
`stringBool_eq` and `boolString_eq` identify the two linked clients.
Their realization theorems supply [typed observations][obs].
Both displays are injective and their ranges are disjoint. The
Boolean suffix or prefix determines the Boolean value. Cancelling
the fixed bytes then recovers the whole string. The byte after the
opening parenthesis distinguishes the orders. These results allow
arbitrary bytes in the string, even quotes and punctuation.

### Lists and the boundary between two strings

[`Strings.ListDisplay.linked_ok`][displaylink] continues the
same List and String slices with [the original Show class, list
formatter and both instances][show]. The cons pattern binds `x`
to the head, shadowing the list parameter. The [proof][displayproof]
reads the compiled fold, including its test for a singleton, and
reuses `Source.append_eq`.

For either selection, [`aux_eq` and `display_eq`][displaylaw] hold
at every element type assignment, for all lists and formatters.
The first result intercalates bytes 59 and 32 between the formatted
items. The second adds brackets. `client_eq` specializes the
original list and string instances, and `realized` gives the
[typed observations][obs] of that client.

`eq_iff` proves that two lists of strings display equally exactly
when the lists agree, provided that every string in both lists
excludes byte 34. There is no such guarantee for arbitrary bytes.
For any two strings `x` and `y`, `collision` identifies the display
of `[x, y]` with that of the singleton containing the bytes
`x ++ [34, 59, 32, 34] ++ y`. For example, two empty strings and
the one string containing `"; "` both print `[""; ""]`.
`list_display_collision` checks the same equation on both native
dictionaries. The Standard executable replay checks the example
through the whole Show file with sliced imports.

### Sets and enumeration order

[`Strings.SetDisplay.linked_ok`][setdisplaylink] checks
[`stringFromSet` and the Show instance][showextra] without adding
a signature to the formatter. The batch reuses the List, String
and Show slices. It includes the original ordering type, SetType
class and `Set_extra.toList` specification. The adapters use a
common datatype table and the [mathematical collection catalogue][collectionmodel]
on both selections. A polymorphic client resolves `show` on sets.

[`display_eq` and `client_eq`][setdisplaylaw] recover the element
method from the Show dictionary. The empty SetType dictionary
contributes no methods. The result is the semicolon-separated list
display between braces. `finite` proves that the list enumerates
the input set without repetitions when the set is finite.
`hol4_iff` and `isabelle_iff` give the meaning of every typed Boolean
test of the client, universally closed over element types.

`agreement` uses the same enumeration on both sides. Each printed
prover is free to choose a different order. For a finite set of
strings with no quote byte, `agrees_iff` proves that **matching
the order is necessary and sufficient** to match the displayed
bytes. Within either link `printSet_inj` reflects equality of
such sets.

Without the quote restriction, `printSet_collision` proves that
**every two-element set of strings** displays exactly like some
singleton. If the enumerator returns `[x, y]`, take the singleton
whose element is `x ++ [34, 59, 32, 34] ++ y`. A singleton
has just one possible enumeration. Both generated prover theories
check the same existence statement as `set_display_collision`.
The witness can depend on the prover's choice of order.

### Concatenation in Standard

[Strings.Concat.linked_ok][joined] certifies the full Standard link
of a [three-file slice][joinbatch], including the HOL4 `CONCAT` printer.
It contains the original recursive list append and right fold, both
byte conversions, the inline `^` operator, `String.concat` and
`String_extra.stringConcat`. The only hypothesis is the selection
`t = .hol ∨ t = .isabelle`.

- `concat_eq` proves agreement with `List.intercalate` at every
  separator and list of byte strings. `boundary` adds exactly one
  separator between two nonempty lists. Empty items still count.
- `stringConcat_eq` proves agreement with `List.flatten` on the same
  domain. `empty_separator` identifies it with the first operation
  at an empty separator.
- `separated_realized` and `flat_realized` give the canonical lookup
  and interpretation required by the [HOL4 and Isabelle observation
  theorems][obs]. They also persist along checked extensions by
  `Numbers.Op.Realized.map`.

The [proof][joinproof] recovers the three type substitutions at each
inlined append from the stored term. The scalar laws apply in the
world where each import or literal was lowered. The kernel checks
both fold equations for both targets. Induction on the input list
then handles the singleton branch and the actual imported right fold.

### What string comparison decides

[Strings.Compare.linked_ok][comparebatch] retains both original inline
declarations of [stringCompare][extra] and the imported ordering type.
For `t = .hol ∨ t = .isabelle`, [`compare_eq`][comparelaw] identifies
the actual export at every pair of inputs with the allocated `EQ`
constructor. The [proof][compareproof] uses uniqueness of a successful
typed check to recover the two lambdas and the constructor reference.
`targets` proves equality of the translated symbol and that constant
function in both linked target models. `distinct_tie` witnesses a
collision using the empty string and one zero byte. The ordering
cannot decide string equality. The native tests below check the full
ordering dictionary and the strict and non-strict comparisons.

### Repetition of a byte

[Strings.Make.linked_ok][makebatch] continues the
[polymorphic List.replicate link][repeatlaw] with the original
[conversion and makeString declarations][string]. Set `isa` to
`false` for HOL4 and `true` for Isabelle.
[`make_eq`][makelaw] proves that the linked body returns
`List.replicate n c` for every natural number and every byte.
`length` gives the exact size and `offset` gives optional lookup
both inside and outside the list. `same_iff` says that two different
bytes give the same string at a common length only when it is zero.
`realized` provides the same typed observation and extension laws as
for concatenation. The proof reads the conversion in the original
List world and specializes the imported replication theorem at
`UInt8`. No printer replaces the body in this link.

### Byte offsets

[Strings.Offset.linked_ok][offset] continues the [Standard List and
List_extra link][index] with the original conversion and
[`String_extra.nth`][offsetsource]. It returns a compiled index and
identifies both the final world and the exported names. The prior
imports use full predicates for the polymorphic equality declaration.
`specialized` reads the two substitutions from the checked body and
identifies the result with the actual list operation at `UInt8`.
`realized` gives the same typed observation and extension laws as
for concatenation.

For any compiled index from this link, `nth_eq` gives the byte at a
valid offset and zero on failure. Zero is the point of the selected
character carrier. Each of the following conditions is necessary
and sufficient for agreement at a string `s` and offset `n`.

| Target | Assumptions | Agreement |
| --- | --- | --- |
| [HOL4 SUB][sub] | `HD (x :: xs) = x` and the HOL4 definitions of `EL` and `TL` | `n < s.length` or `HD [] = 0` |
| [Isabelle List.nth][isanth] | The zero and successor equations on nonempty lists | `n < s.length` or `nth [] (n - s.length) = 0` |

The examples use bytes 195 and 169, the UTF-8 encoding of U+00E9.
Offset 1 returns 169. Offset 2 separates the linked result from a
completion with `HD [] = 255`. Neither prover requires that choice.

### Transform's right fold

[Transform.Fold.linked_ok][migrationdefs] checks a Standard batch
containing [List's recursive binding and printers][listfold] and
[the nested migration alias][migrationline]. Only the import facade
and enclosing module are reduced. With either prover selection,
[`swapped`][migrationlaw] gives
`Transform.List.fold_right f xs z = List.foldr f z xs` in Lem order.
`fold_right` identifies this value with Lean's right fold by reusing
the [compiled List equation][listlaw]. The two type parameters are
independent, and there are no restrictions on the function or seed.

`targets` compares the linked alias with a lambda that reorders the
arguments of the original linked global. Both typed translations
hold at every common type substitution in the induced models.
The HOL4 translation takes a vocabulary. The prover runs below
separately check the printer's choice of argument order.

### Set iteration in Transform

[Transform.Iteration.linked_ok][itdefs] continues the
[mathematical iteration link][itsource] with the original
[Set.lfp signature and body][legacyset]. The facade re-exports
Basic_classes, Set and Set_extra. [`swapped` and `imported`][itthms]
identify the result with `Set_extra.leastFixedPointUnbounded f x` for
every element type, dictionary, seed `x` and update `f`. As with
the fold, `targets` gives both typed equations for every common
substitution and HOL4 vocabulary.

`trace` gives the result of any finite run. On divergence, `outside`
identifies the model's result with the designated point at the set
type. The [iteration guide][iteration] gives the order and termination
hypotheses for leastness. Monotonicity is unnecessary for the alias
equation.

The printed backends **disagree** even for Booleans. Start from the
empty set and use the constant function returning `{True}`.

- HOL4's `migration_lfp_step` proves the recursive equation on every
  finite element type. A failed inclusion test strictly decreases the
  size of the complement when the two sets are united. This discharges
  both hypotheses of the generated recursion theorem.
  `migration_lfp_result` proves that the result contains the seed
  and passes the inclusion test. `migration_lfp_agreement` proves
  that it equals the seed exactly when `f seed` is already a subset
  of the seed. The Boolean example returns `{True}`.
- Isabelle's `migration_lfp` proves that the generated client always
  returns its seed. [The printed loop][isalfp] starts by testing whether
  the seed is a proper subset of itself. In the example the result is
  empty and fails the inclusion test.

For any seed in the source termination domain, `returns_seed_iff`
characterizes agreement with this Isabelle result exactly by the
initial test `f x subset x`.

## Verification

```sh
make check CHECK_TARGETS="\
+Silmaril.Logic.Lem.Library.Strings.Compare.Thms \
+Silmaril.Logic.Lem.Library.Strings.Concat.Thms \
+Silmaril.Logic.Lem.Library.Strings.DecimalDisplay.Thms \
+Silmaril.Logic.Lem.Library.Strings.Linked.Thms \
+Silmaril.Logic.Lem.Library.Strings.ListDisplay.Thms \
+Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Thms \
+Silmaril.Logic.Lem.Library.Strings.PairDisplay.Thms \
+Silmaril.Logic.Lem.Library.Strings.Make.Thms \
+Silmaril.Logic.Lem.Library.Strings.Offset.Thms \
+Silmaril.Logic.Lem.Library.Strings.Pattern.Tests \
+Silmaril.Logic.Lem.Library.Strings.SetDisplay.Thms \
+Silmaril.Logic.Lem.Library.Strings.Signed.Thms \
+Silmaril.Logic.Lem.Library.Strings.Source.Display \
+Silmaril.Logic.Lem.Library.Strings.Tests \
+Silmaril.Logic.Lem.Library.Transform.Fold.Thms \
+Silmaril.Logic.Lem.Library.Transform.Iteration.Thms \
+Silmaril.Logic.Lem.Library.Transform.Options.Thms \
+Silmaril.Logic.Lem.Library.Transform.Thms \
+Silmaril.Logic.Lem.Recursion.Ranked.Tests \
+Silmaril.Logic.Lem.Standard.Tests"
python3 -B tests/lem/library/strings/verify.py /path/to/lem standard
python3 -B tests/lem/library/strings/verify.py /path/to/lem standard --full-imports
```

The [regressions][tests] continue a linked source chain and check
unannotated pair displays with the Boolean and string arguments
in both orders. They run Show with embedded quote, zero and high
bytes, distinguish a live Isabelle body
from the HOL4 decimal external, and reject swapped or mistyped printers.
The [replay][replay] checks the hashes of the pinned library files.
It attempts all five original import closures and reports the first
link failure for each selection. [Separate fixtures][fixtures] replay
unaltered declaration ranges with imports cut down to their dependencies.
Transform's import facade re-exports the needed original declarations.
The runner checks list, option and pair display, concatenation, the comparison
counterexample, repetition of byte 255 and of a matched head, nested
option patterns, the reordered fold and all four HOL4 numeric display
instances. The numeric fixture retains just the
less-than field of the imported signed orderings. It exercises zero,
positive and negative inputs. The same reduced imports omit equality,
which the live Isabelle wrappers require. A separate probe retains the
original Basic_classes equality section, Num instances, both helpers,
all four wrappers and their 14 assertions. The executable profile rejects
the polymorphic equality specification at Basic_classes line 55.
The five complete closures and the probe for decimal recursion are
diagnostic.

The [corpus replay][checkpoint] tries the unmodified import graphs
under both the executable and mathematical profiles. It includes
Transform even though the pinned compiler rejects that file. To
inspect the first failure for each root and target, run
`python3 -B tests/lem/checkpoint.py --out /tmp/lem-checkpoint.json`.

The string test's `standard` command runs a [second link][full] with the
[certified mathematical profile][fullmodel] and sliced imports.
It keeps **all** of String, String_extra, Show and Show_extra on both
targets. It also retains the full Basic_classes, Bool, Function, Maybe
and Tuple files. The Num, List and List_extra ranges include the
original equality and ordering instances, index, replication and
partial lookup. It checks all five Show_extra instances, including
clients for sets of Booleans and relations on Booleans.

The test requires both inferred formatter signatures and their
dictionary arguments. For `stringFromSet` the argument formatter
takes an element and the constraint is SetType. For
`stringFromRelation` it takes a pair of elements of the same type.
The constraints are Eq followed by SetType on **the element type**.
The native runner compares both signatures with Lem's `-print_env`.
The [class guide][classes] explains why the inferred order differs
from the explicit order at `Relation.transitiveClosure`.

Both modes link a separate, explicitly typed client. Its selector
takes two Booleans and the two possible set displays. The inputs
come from the real transitivity, pruning and membership operations.
The client uses `stringFromSet` but never calls `stringFromRelation`.
The [equation checker][migrationequation] compares its elaborated
body with the saved body of `stringFromRelation`. Success gives
agreement for all type assignments and arguments and under arbitrary
type substitution in both induced target models. Changing the second
membership test to use the original relation still typechecks and
fails this comparison. The native triangle below shows why the
change matters. This is a replay of a proof-producing check. The
imported operations retain their own semantics and printer obligations.

With `--full-imports` (also spelled `--full-list`), **every file
imported by String, String_extra, Show and Show_extra is intact**.
The driver also keeps Map and Map_extra for the migration clients.
The larger run uses two explicit parameters.

- The ordinary mathematical profile rejects the unguarded
  [`List_extra.unfoldr`][unfoldr] equation. It has no finite-list
  solution for a producer that repeats its state forever. The
  [opt-in rule][unfoldadapter] uses [finite traces][unfolddomain]
  and the empty list outside the termination domain.
- HOL4 prints [`Set_extra.toOrderedListBy`][arbsite] as `ARB` at a
  function type. The [ordered-list adapter][arb] takes the function
  as a parameter. As in the migration replay, it is instantiated
  with a constant empty list. This gives no sorting guarantee.
  Show_extra uses `toList`, a separate operation.

Neither parameter is evaluated. Both modes check the complete list
of unavailable Transform signatures. The larger mode keeps the
migration file except [line 213][find] and requires 14 Set, 7 Pmap
and 21 remaining List aliases. Its Pervasives_extra facade still
re-exports only the modules needed by these clients. The separate
[migration checker][migrations] tests the one-name repair and
can request all 28 dependencies.

The mathematical link checks the names, order and both byte offsets
of all 28 String and 14 String_extra assertion expressions. It checks
that both decimal helpers and the signed wrappers are live, and that
only HOL4 selects unsigned externals. The HOL4 client evaluates all
four methods, including both signs of `10^40 + 9`. The Isabelle
client typechecks. Applying its unsigned wrappers would require
evaluating full predicate equality. The Standard-only driver stops after
elaboration of the assertions. The prover runs below also check their
linked sentences.

### Generated prover theories

Use Python 3.12 or newer, build `bin/lem` at the [pin][pin] and follow
the [HOL4 and Isabelle2026 setup][setup]. The runner checks the hashes
of the generated theories and support files before making the
compatibility changes below. It works in a temporary directory.

```sh
python3 -B tests/lem/library/strings/verify.py /path/to/lem hol
python3 -B tests/lem/library/strings/verify.py /path/to/lem isa --word-lib /path/to/afp-Word_Lib-2026-10-26.tar.gz
```

Both runs build the complete Show_extra and Num_extra import closures and prove the
28 unconditional String and 14 String_extra assertions. They check
the names in source order and reject open assertions and oracle
dependencies. Isabelle uses `code_simp` in place of `normalization`.
HOL4 uses the current dynamic flag API and a proof-producing auxiliary
runner. The generated definitions and assertion terms stay unchanged.

### Matching the selected sentences

Import [Library.Strings.Emitted.Thms][semitted]. The prover commands
above also replay all 42 kernel conclusions against the selected Lem
assertions. The source link uses complete files for Bool, Basic_classes,
Maybe, Function, Tuple, Num, List, Assert_extra, List_extra, String,
Show and String_extra. It uses the mathematical Standard profile plus
the guarded unfoldr rule described above. Neither Show nor Show_extra
contributes a selected assertion. The separate full-import display
test includes Show_extra and its collection dependencies.

Use `--keep-readback DIR` on either prover command to save both
`.fields` files and the checked `StringReadback.lean` under a new
`DIR/hol` or `DIR/isa` directory.

The [runner][sreplay] checks the source, generated theories and both
ordered exports by SHA-256. The shared [typed reader][sreader] checks
the target, renamed auxiliary theory, assertion label, types and
entire term. Three Isabelle lemmas allow an arbitrary list element
type. The kernel instantiates `stringLength_0`, `empty_string_0`
and `string_patterns_0` at `char` before export. Isabelle's
`String.char.Char` receives eight bits, least significant first.
The shared numerical reader stores a positive Isabelle `num` by its
predecessor. Its `fromDigit` conversion recovers the natural number
used for repetition counts, lengths and decimal inputs.
The HOL4 reader requires every `CHR` to have a closed argument below
256. The native ground types identify strings with lists of characters.
The linked source keeps the two operand types distinct.

- [Source.standard? and Source.guarded?][sinputs] require the
  structural equality installation job and the final lookup. The
  comparator law follows from that job and the predicate model.
  [Source.normal_eq][sclaims] justifies expanding the saved methods
  and the live decimal wrappers. The scalar comparisons used by
  those wrappers specialize the same structural symbol, including
  its full type substitution.
- [Compared][sexprs] retains the typed operands on both sides, their
  individual values, the negation and the exact native equality
  operator. The selected source method must recognize equality on
  **all** inputs. For the three list comparisons, [Saved.Checked.equation][ssaved]
  identifies the actual polymorphic `List.listEqualBy` with
  `Classes.Examples.listEqualBy` by induction. Its conditional
  comes from the selected conjunction directive. The empty-string
  pattern has a separate exact syntax check and uses the pattern
  kit's empty test. Equivalent values of compound operands can
  have different syntax. The export hashes independently pin the
  exact native terms.
- [check][scheck] requires one true paired result per selected
  obligation in order, with no duplicate keys. On success,
  `selected_sentence` associates each active source expression,
  including its span, with the matching kernel row and proves its
  sentence in both its original and final worlds. `targets` transfers
  it to the induced HOL4 and Isabelle models. For a single row
  `Observation.sentence_iff` applies even when both sides are false.
  `hol4_iff` needs standard carriers and agreement on the referenced
  globals. `isabelle_iff` needs a representation of the ground model
  in the indicated frame.

The Lean kernel checks the interpretation and byte range of **every
literal export**. It also proves the actual source sentences for
`char_simple_0` through `char_simple_5` and `string_simple_0`
through `string_simple_3` under reduced imports. The [literal
checker][slit] derives both proposed operands from the native term.
Kernel conversion checks the typed source syntax including the chosen
dictionary. The scalar model gives the values of the source literals
across the carrier transport. These ten proofs retain the original
assertion offsets.

For a closed comparison with **complete source declarations**, add
`--original-declarations` to either prover command. This additional
kernel check parses the four unchanged files with `lem_files%`.
`--keep-readback DIR` then also saves `StringDeclarations.lean`.
The [generator][sdecls] places its proofs in
`StringReadback.hol.Original` or `StringReadback.isa.Original`.

- `source_order` matches the selected labels, including the two
  empty Show lists, with the actual exported rows. Separate proofs
  check the theory, target, counts and absence of nested modules.
- `unchanged` identifies the ten complete declaration nodes in
  the two input batches, including source spans. `linked_literals`
  pairs them in order with the corresponding native rows. Each
  witness retains the typed observation, the selected key, kind
  and expression, and satisfaction in both worlds of the reduced
  Standard link.

The four-file parser proof can use substantially more memory than
reading the exports. To recheck the saved files from the repository
root, set `D` to the absolute path of `DIR/hol` or `DIR/isa`.

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false --root="$D" \
  -o "$D/StringReadback.olean" "$D/StringReadback.lean"
LEAN_PATH="$D" lake env lean -DwarningAsError=true -DautoImplicit=false \
  --root="$D" "$D/StringDeclarations.lean"
```

For the **complete** link, the driver evaluates the proved checker.
There is no closed Lean theorem that this twelve-file computation
succeeds. The independent prover proofs, the kernel interpretation of
the fields and the full linked replay have distinct trust boundaries.
The byte and decimal interpretations use the contracts above. The
cross-model results do not verify the native printers or the ML
serialization. The [negative tests][slogical] reject swapped, missing,
duplicated and relabeled rows, changed bytes in a true inequality,
a false positive equality and out-of-range HOL4 codes with unchanged
low bits. The [library tests][stests] also reject a well-typed
change to the unequal-length branch of the list comparator and
audit transitive axiom dependencies.

### Display and migration laws in the generated theories

The [HOL4][hdisplay] and [Isabelle][idisplay] proofs cover character
codes, the empty separator, the boundary between nonempty lists,
repetition and valid byte offsets, comparisons, list and string display,
and the original display dictionaries for Booleans, options, pairs,
lists, sets and numbers. Set display has a distinct enumeration witness
for finite sets. Its order is unspecified. HOL4 discharges the two
helper termination conditions by the measure of the first argument
and proves agreement with
`num_to_dec_string` for every input. Isabelle proves the two live
helper bodies agree and finishes the list recursion proofs.
`signed_roundtrip` and `integer_roundtrip` prove that the actual
`integerOfString` reads the outputs of the two signed display
dictionaries back to the original integer for every input. The
Isabelle proof uses the [generated parser laws][ilaws] and a fold
invariant for every accumulator. HOL4 uses the native decimal
inversion and digit theorems.

`display_relation` describes exactly when the formatter prints
`trancl of ` and uses the smaller set. Both provers check when that label
correctly describes the relation.

- `ranked_reduction` assumes transitivity and a natural-number
  rank that strictly increases on every edge between distinct
  vertices. The transitive closure of the pruned relation is then
  the original relation. Each removed edge splits into two with
  smaller rank differences. Self-loops are allowed.
- `finite_order_reduction` derives the rank for every finite,
  transitive, antisymmetric relation by counting strict predecessors.
  These are sufficient conditions. They give no ordering or
  injectivity guarantee for the printed enumeration.

`display_triangle` shows why finiteness and transitivity alone
are insufficient. Take all nine directed edges
on vertices 0, 1 and 2, including the self-loops. For each edge
there is an intermediate vertex different from its endpoints.
[Pruning][edges] removes every edge. For every element formatter
the resulting string is `trancl of {}`. The closure of the empty
relation is empty, although the input is finite, transitive and
nonempty. This also refutes the adjacent closure lemma as written.

The pinned compiler rejects [Transform.List.find][find] on both
selections because `find_non_pure` is unbound. The driver checks this
diagnostic and reruns the compiler on the original blocks on either
side of line 213. That check covers emission only.

The separate [migration checker][migrations] covers all 47 value
exports after repairing only the unbound name to `findNonPure`.
It compares the original bodies with independently typed expressions
over their imports, including dictionary arguments and permutations.
The string replay keeps the upstream spelling and omits the failing
declaration in the positive run.

Standard and both backends also run the same [migration client][client].
It uses the option and list aliases from a smaller slice of Transform.
Its facade re-exports the real List, Maybe, Num and List_extra modules.
The native run generates the client separately so Transform's pattern
declaration cannot change match compilation in the original libraries.
Each prover checks all three branches of nested option projection,
both option constructors, append, head and tail on nonempty lists,
and the fold for every input. HOL4 prints `FOLDR f z xs`. Isabelle
prints `List.foldr f xs z`. Standard folds two distinct Booleans into
a nonempty list accumulator and checks the order and seed. These checks
cover the selected declarations and do not verify the compiler.

### Migration aliases for collections

The native and mathematical runs add a call to `Set.lfp` to a
temporary copy of the [second client][collections]. The [migration
checker][migrations] uses the original six collection exports. The
facade adds the original Basic_classes, Set, Set_extra and Map.
`migration_collections` gives the printed list index, proves that
`Set.choose s d` ignores `d` and selects a member when `s` is nonempty,
and checks that `Set.to_list` enumerates a finite set without
duplicates and has length `Set.cardinal s`.

The shorter mathematical Standard test requires Set.size, Set_extra.choose,
Set_extra.toList, Map.lookup, Map.all and Map.any after linking their
original import declarations. It also checks the same migration slice
as the native runs and requires all seven collection client exports.
[`cardinal = Set.size`][cardinal] has no explicit specification.
The class adapter infers the `SetType` constraint at the original
binding. The test adds no signature and does not execute collection
choice or quantification.

[`Pmap.exist p m = any`][pmap] ignores **both** arguments and returns a
function still expecting a predicate and a map. `migration_map`
describes the resulting four-argument function and `Pmap.for_all`
on the actual printed map. Both tests range over entries in the map.
The [written Map.all][mapall] instead requires *every* key and value
to satisfy both the predicate and the lookup equality. Map.any
negates that condition for the complemented predicate.

`migration_map_agreement` compares the printed and written conditions
using mathematical equality and total quantifiers. They agree if
every key maps to every value. Otherwise the universal tests agree
exactly when the printed test is false, and the existential tests
exactly when the printed test is true. `migration_empty_map` gives a
counterexample to each unconditional agreement for every predicate.
These statements compare the generated client with the displayed
formulas. They make no assumption about arbitrary Lem equality
dictionaries or implementation of the other migration aliases.

[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[standard]: lem-standard.md
[extra]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string_extra.lem
[show]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show.lem
[showextra]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/show_extra.lem
[transform]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem
[holchar]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/stringScript.sml#L16-L58
[isachar]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/String.thy
[ascii]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/ASCIInumbersScript.sml#L14-L109
[pos]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/numposrepScript.sml#L15-L49
[dec]: ../../../Silmaril/Logic/Lem/Library/Strings/Thms.lean
[linked]: ../../../Silmaril/Logic/Lem/Library/Strings/Linked/Thms.lean
[obs]: ../../../Silmaril/Logic/Lem/Library/Numbers/Thms.lean
[sites]: ../../../Silmaril/Logic/Lem/Library/Lists/Sites.lean
[tests]: ../../../Silmaril/Logic/Lem/Library/Strings/Tests.lean
[string]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string.lem
[patterns]: ../../../Silmaril/Logic/Lem/Library/Strings/Pattern/Sites.lean
[kit]: ../../../Silmaril/Logic/Lem/Library/Strings/Pattern/Defs.lean
[firstmatch]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Standard/Thms.lean
[absent]: ../../../Silmaril/Logic/Lem/Library/Transform/Thms.lean
[specs]: ../../../Silmaril/Logic/Lem/Library/Transform/Specifications/Defs.lean
[display]: ../../../Silmaril/Logic/Lem/Library/Strings/Source/Display.lean
[batch]: ../../../Silmaril/Logic/Lem/Library/Strings/Source/Defs.lean
[equations]: ../../../Silmaril/Logic/Lem/Library/Strings/Source/Thms.lean
[replay]: ../../../tests/lem/library/strings/verify.py
[fixtures]: ../../../tests/lem/library/strings/standard.py
[checkpoint]: ../../../tests/lem/checkpoint.py
[setup]: lem-numbers.md#all-generated-assertions
[hdisplay]: ../../../tests/lem/library/strings/StringDisplayScript.sml
[idisplay]: ../../../tests/lem/library/strings/String_Display.thy
[find]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L213
[option]: ../../../Silmaril/Logic/Lem/Library/Transform/Options/Thms.lean
[maybe]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L17
[optionbody]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L34-L40
[signed]: ../../../Silmaril/Logic/Lem/Library/Strings/Signed/Thms.lean
[parser]: ../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Thms.lean
[ranked]: lem-recursion.md#a-changing-accumulator-and-a-quotient
[ilaws]: ../../../tests/lem/library/numbers/NumberLaws.thy
[joined]: ../../../Silmaril/Logic/Lem/Library/Strings/Concat/Thms.lean
[joinbatch]: ../../../Silmaril/Logic/Lem/Library/Strings/Concat/Defs.lean
[joinproof]: ../../../Silmaril/Proofs/Logic/Lem/Library/Strings/Concat.lean
[migrationdefs]: ../../../Silmaril/Logic/Lem/Library/Transform/Fold/Defs.lean
[migrationlaw]: ../../../Silmaril/Logic/Lem/Library/Transform/Fold/Thms.lean
[migrationline]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L209
[listfold]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L339-L349
[listlaw]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Literal/Thms.lean
[client]: ../../../tests/lem/library/strings/migration_client.lem
[full]: ../../../tests/lem/library/strings/Logical.lean
[fullmodel]: ../../../tests/lem/standard/Logical.lean
[makebatch]: ../../../Silmaril/Logic/Lem/Library/Strings/Make/Defs.lean
[makelaw]: ../../../Silmaril/Logic/Lem/Library/Strings/Make/Thms.lean
[repeatlaw]: ../../../Silmaril/Logic/Lem/Recursion/NatMatch/Examples.lean
[comparebatch]: ../../../Silmaril/Logic/Lem/Library/Strings/Compare/Defs.lean
[comparelaw]: ../../../Silmaril/Logic/Lem/Library/Strings/Compare/Thms.lean
[compareproof]: ../../../Silmaril/Proofs/Logic/Lem/Library/Strings/Compare.lean
[offset]: ../../../Silmaril/Logic/Lem/Library/Strings/Offset/Thms.lean
[offsetsource]: ../../../Silmaril/Logic/Lem/Library/Strings/Offset/Defs.lean
[index]: ../../../Silmaril/Logic/Lem/Library/Lists/Index/Thms.lean
[sub]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/string/stringScript.sml#L253
[isanth]: https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/HOL/List.thy
[collections]: ../../../tests/lem/library/strings/collections_client.lem
[pmap]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L187-L188
[mapall]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/map.lem#L232-L243
[edges]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L689-L698
[cardinal]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L138
[digits]: ../../../Silmaril/Logic/Lem/Recursion/Ranked/Digits.lean
[digitstest]: ../../../tests/lem/recursion/Digits.lean
[displaylink]: ../../../Silmaril/Logic/Lem/Library/Strings/ListDisplay/Defs.lean
[displayproof]: ../../../Silmaril/Proofs/Logic/Lem/Library/Strings/ListDisplay.lean
[displaylaw]: ../../../Silmaril/Logic/Lem/Library/Strings/ListDisplay/Thms.lean
[decimaldisplay]: ../../../Silmaril/Logic/Lem/Library/Strings/DecimalDisplay/Thms.lean
[decimalfiles]: ../../../Silmaril/Logic/Lem/Library/Strings/DecimalDisplay/Defs.lean
[decimalproof]: ../../../Silmaril/Proofs/Logic/Lem/Library/Strings/DecimalDisplay.lean
[frominteger]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L2137-L2147
[linkedparser]: ../../../Silmaril/Logic/Lem/Library/Numbers/Decimal/Isabelle/Thms.lean
[unfoldr]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L161-L168
[unfolddomain]: lem-recursion.md#when-list_extraunfoldr-has-finite-outputs
[pairlink]: ../../../Silmaril/Logic/Lem/Library/Strings/PairDisplay/Defs.lean
[pairs]: ../../../Silmaril/Logic/Lem/Library/Strings/PairDisplay/Thms.lean
[classes]: lem-classes.md
[unfoldadapter]: lem-lists.md#opt-in-guarded-unfoldr
[itdefs]: ../../../Silmaril/Logic/Lem/Library/Transform/Iteration/Defs.lean
[itthms]: ../../../Silmaril/Logic/Lem/Library/Transform/Iteration/Thms.lean
[itsource]: ../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Thms.lean
[iteration]: lem-recursion.md#bounded-iteration-and-partial-tail-recursion
[legacyset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L150-L151
[isalfp]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L436-L438
[setdisplaylink]: ../../../Silmaril/Logic/Lem/Library/Strings/SetDisplay/Defs.lean
[setdisplaylaw]: ../../../Silmaril/Logic/Lem/Library/Strings/SetDisplay/Thms.lean
[collectionmodel]: ../../../Silmaril/Logic/Lem/Library/Collections/Catalog/Thms.lean
[migrations]: lem-directives.md#checking-the-migration-library-and-its-clients
[maybedisplay]: ../../../Silmaril/Logic/Lem/Library/Strings/MaybeDisplay/Defs.lean
[maybelaw]: ../../../Silmaril/Logic/Lem/Library/Strings/MaybeDisplay/Thms.lean
[maybeview]: ../../../Silmaril/Logic/Lem/Library/Structural/Maybe/Thms.lean
[arbsite]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L106-L113
[arb]: ../../../Silmaril/Logic/Lem/Library/Collections/Ordered/Thms.lean
[migrationequation]: ../../../Silmaril/Logic/Lem/Directives/Refactoring/Imports/Thms.lean

[semitted]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Thms.lean
[sreplay]: ../../../tests/lem/library/strings/verify.py
[sdecls]: ../../../tests/lem/library/strings/declarations.py
[sreader]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Defs.lean
[sinputs]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Imports.lean
[sclaims]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Claims.lean
[sexprs]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Expressions.lean
[ssaved]: ../../../Silmaril/Logic/Lem/Library/Lists/Equality/Saved/Thms.lean
[scheck]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Batch.lean
[slit]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Literal.lean
[slogical]: ../../../tests/lem/library/strings/Logical.lean
[stests]: ../../../Silmaril/Logic/Lem/Library/Strings/Emitted/Tests.lean
