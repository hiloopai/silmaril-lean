# Starlark collection store

The store follows the same Bazel-team core dialect as the scalar API, at
specification commit `c0af0ea03dc90d3bbc021394b693e6957cc15030` (2026-02-06).
The SHA-256 of the raw `spec.md` is
`9e1e2b52717512968270bc99ca79aa8c9014df99a9befd0b47eed59c7c848597`.
[Specification][spec] · [Scalar API](starlark.md)

## Supported code and observations

`Silmaril.Languages.Starlark.Lists.Thms` exposes the resolved code, store,
denotation and operational rules. Resolved expressions cover the following families.

- Scalar values `None`, Booleans and exact integers, with resolved binding reads.
- List, tuple and dictionary displays, with arbitrary nesting. The compiler-facing
  dictionary entry spine builds from earlier entries to later entries.
- Subscript reads from lists, tuples, dictionaries, ranges and valid UTF-8 strings,
  slice reads from lists, tuples, ranges and valid UTF-8 strings, and the one-argument
  list method `append`.
- [List and tuple equality and membership](#list-and-tuple-equality-and-membership) over the admitted recursive value profile.
- [List and tuple ordering](#list-and-tuple-ordering) by equality along the common prefix and the first unequal pair.
- [Dictionary equality](#dictionary-equality) by canonical keys and live values.
- [Dictionary membership](#dictionary-membership-and-lookup-profiles) by checked key lookup.
- [String and range membership](#string-and-range-membership) by substring search and exact stride offsets.

The statement forms are name and subscript assignment, evaluation for effects,
`pass`, and sequencing. `Lists.Iteration.Thms` adds function-body conditionals,
`for` over lists, tuples, dictionaries and ranges, `break`, `continue` and
`return`. Loop targets can be names or nested tuple/list patterns of names.
A bare return lowers to the scalar value `None`. The suite index
counts lexical loop depth and rules out unscoped `break` and `continue`.
Callers supply resolved binding slots and enforce source rules such as
single-assignment globals and function-only control. The scalar entry points
and theorem signatures from #2144 remain source-compatible.
[Code and store](../../../Silmaril/Languages/Starlark/Lists/Defs.lean) · [Suites](../../../Silmaril/Languages/Starlark/Lists/Iteration/Defs.lean)

An allocation gives each collection a fresh address in one heap. Name
assignment copies values and therefore preserves references. Address numbers
are internal to a particular heap. A future shared-syntax agreement theorem
can compare effects under a correspondence of reachable addresses.
Tuple fields are immutable, and a tuple can hold a reference to a mutable
collection. That collection can be updated through the reference.
[Identity][identity] · [Lists][lists] · [Tuples][tuples] · [Dictionaries][dicts]

List and tuple indexes accept integers in `[-length, length)`, with negative
indexes measured from the end. List and tuple elements evaluate left to right.
Indexed assignment evaluates its RHS before its receiver and index.
`append` selects the method on the receiver before evaluating its argument and
checks mutability after argument evaluation. A successful append returns
Starlark `None`. A failure retains the state reached by the preceding
operands. Error tags carry the relevant failure kind and may include the
index, address, key, or binding. A bad address or an address of the wrong
kind is a model error for malformed host-supplied states. Resolved code has
no address literal.
[Subscripts][index] · [Assignments][assign] · [Denotation](../../../Silmaril/Languages/Starlark/Lists/Denotation/Defs.lean)

## List and tuple equality and membership

`Code.compare` admits equality, membership and ordered comparisons. Both
operands evaluate left to right, and an operand failure retains its
reached state. `AtomSafe.compare` admits a comparison of two call-free
atoms. The native expression rule supports general operands, including
calls, and the lowering theorem stages these operands once.
[Comparisons][comparisons] · [Membership][membership] · [Resolved code](../../../Silmaril/Languages/Starlark/Lists/Defs.lean)

An equality test admits nested lists, tuples and dictionaries, strings and scalar values
(`None`, Booleans, exact integers and binary64). Scalar leaves use the exact
numeric comparator, including mixed int/float and Boolean distinctions.
When both values belong to this profile, different types other than mixed
numbers compare unequal. Equality on two sequences of the same kind reads their live cells
left to right, check length, then test corresponding fields in order. Sequence
membership tests each field as the left operand of equality with the needle.
Length mismatch, first unequal field and first
membership hit stop their respective traversals. A reached out-of-profile value
produces a type error. A reached malformed sequence address produces the
corresponding store error. The comparison only reads the heap after evaluating
its operands, so it sees preceding mutations and preserves the reached state
on success or error.
[Exact scalar comparison](starlark-builtins.md#scalar-numeric-comparison) · [Rules](../../../Silmaril/Languages/Starlark/Lists/Comparison/Operational/Defs.lean)

`scans_iff_scan` proves agreement for the reusable ordered traversal given
agreement for an individual test. `equalAt_iff`, `containsAt_iff` and
`tests_iff_evaluate` lift that agreement through nested fields and the four
operators. `eval_iff_denote` covers the exact result and whole reached state
after evaluating both operands. A fixture compares and looks up separately
allocated nested tuples with equal numeric leaves, and checks that their
canonical key encodings agree. Comparison reads the actual fields, independently
of the dictionary cache.
[Theorems](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean) · [Lean fixtures](../../../Silmaril/Languages/Starlark/Lists/Comparison/Checks.lean) · [UTF-8 coverage](starlark-frontend.md#comparison-membership-and-negation)

The comparison budget models the pinned Go default of 10. Every reached
equality comparison needs a positive budget, and each nested pair of sequence
fields consumes one level. Nine singleton levels followed by a scalar can
compare successfully. Ten such levels reach a depth error at the scalar.
Membership starts a fresh budget for each candidate and stops on the first
error or hit. Equal addresses still traverse fields. The pinned Go controls
confirm a list containing NaN compares equal to itself, while a reached
self-cycle or mixed list–tuple cycle reports a depth error. An earlier length
or field mismatch can leave the cycle unreached. The spec gives no depth
limit. Go’s limit is configurable. The dictionary key cache has its own
unbounded key-match policy.
[Go list membership and comparison][go-list-compare] · [Go sequence fields][go-slice-compare] · [Go tuple membership][go-tuple-has] · [Go depth check][go-depth] · [Paired Go controls](../../../scripts/starlark/binary64/check.go) · [Dictionary key policy](starlark-builtins.md#numeric-dictionary-keys)

## List and tuple ordering

The core spec admits lexicographic order for same-type lists and same-type
tuples. The checked operation reads their live cells left to right after
both source operands evaluate. It tests corresponding fields for equality
along the common prefix, then applies the requested operator to the first
unequal pair. Equal paired fields leave the lengths to decide. This permits
equal fields without an ordering, such as `None` and equal dictionaries.
A selected unequal, incomparable pair raises a type error. A reached
equality error propagates before an ordering can be selected. The scan
skips all later fields after a decision and uses the existing equality
profile, including its dictionary key policy.
[Core comparison spec][comparisons] · [Go prefix and length rules][go-slice-compare] · [Dictionary lookup profiles](#dictionary-membership-and-lookup-profiles)

Every reached pair needs a positive comparison budget. A containing sequence
passes its budget minus one to both the field equality test and any selected
field ordering. Each sibling uses that same reduced budget. Prefix traversal
recurs structurally on the remaining fields. Address identity gives no
shortcut, so recursive comparisons that follow a cycle to the budget limit
raise a depth error. An earlier differing field or an exhausted side can
leave a cycle unread. These rules model Go's default budget of ten.
NaNs compare equal regardless of payload, and a selected NaN orders above
positive infinity. The numeric controls check this through lists and tuples.
[Go depth rule][go-depth] · [Go float comparison](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L495-L517) · [Paired Go controls](../../../scripts/starlark/binary64/check.go)

`lexicographic_equal_prefix` drops any successfully equal paired prefix.
`lexicographic_first_difference` identifies the exact result of the selected
pair for arbitrary remaining tails. `orderedAt_iff` links the independent
traversal rules to the bounded executable operation. The existing
`eval_iff_denote` and frontend `compare_agrees` theorems carry those results
through operand effects, including RHS mutation visible through a left alias.
[Ordering theorems](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean) · [Exact state controls](../../../Silmaril/Languages/Starlark/Lists/Comparison/Checks.lean) · [UTF-8 coverage](starlark-frontend.md#comparison-membership-and-negation)

## Lazy range equality

`==` and `!=` admit two directly reached range operands. They compare the
lengths, then the first element if nonempty, then the step if there are at
least two elements. The exclusive stop matters only through the length;
empty ranges all compare equal, and singletons do not compare their steps.
The operation computes only descriptor properties: it traverses no cursor
and does not read or allocate any Starlark heap cell.

`sequenceEquals_iff_collect` proves the descriptor criterion equivalent to
exact equality of the existing cursor's yielded sequences. `EqualOperands`
uses a pointwise sequence specification and `tests_iff_evaluate` links it to
the executable rule. In source, the left operand runs first, the right
operand runs only after left success, and the comparison runs only after
both succeed. Earlier effects survive faults and the comparison returns the
entire reached state unchanged. The recursive equality used inside lists,
tuples and dictionaries is unchanged, as are mixed operands, membership,
ordering and range's unhashable status.

The same rule as [pinned Go](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L907-L939)
applies where the range descriptors agree. Lean retains exact integer range
construction; no parity is claimed for Go constructor bounds or native-width
wraparound in its length arithmetic. The differential uses zero-value Go
options and includes both stride signs, sliced ranges, and sequences with
billions of elements. Wider mixed/nested cases and checked integer-domain
controls are separate from the shared comparisons.
[Sequence theorem](../../../Silmaril/Languages/Starlark/Lists/Comparison/Range/Thms.lean) ·
[Source checks](../../../Silmaril/Languages/Starlark/Frontend/Module/RangeEqualityChecks.lean)

From the repository root, using a clean checkout of the pinned Go module:

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks \
  +Silmaril.Languages.Starlark.Lists.Comparison.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/RangeEqualityFixtures.lean /tmp/starlark-range-equality
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/range-equality-oracle.go" /tmp/starlark-range-equality)
```

## String and range membership

String membership recognizes contiguous substrings, including the empty
substring, and rejects a nonstring needle. `stringContains_true_iff` states
the result in terms of the exact character sequence. Lean strings are valid
UTF-8 and the search applies no Unicode normalization. Pinned Go uses byte
substring search. Valid UTF-8 inputs yield the same matches. If either
ordinary operand is a raw fragment (for example, sliced through a code
point), the checked search matches the original bytes. A distinct `bytes`
needle is not an ordinary string, even if its payload is valid UTF-8.
[Spec membership][membership] · [String theorem](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean) · [Pinned Go string membership](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L606-L612)

Range membership checks that the needle's distance from `start` is divisible
by the nonzero stride and that the quotient lies in `[0, length)`. It uses
exact integers without enumerating elements. `RangeValue.contains_iff`
characterizes a hit as equality with a valid offset, for either stride sign
and an exclusive stop. The pinned spec describes membership as numeric
equality to a member. The normalized rule therefore accepts an integral
binary64 needle at its exact integer value, treats fractional and nonfinite
numbers as misses, and rejects nonnumbers. Pinned Go truncates finite floats
toward zero, errors on NaN or infinity, and treats any converted needle
outside signed 32-bit bounds as a miss. Its range descriptor also uses host
`int` arithmetic. The UTF-8 module grammar supplies integer literals. The
binary64 oracle exercises float needles directly.
[Spec range](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#range) · [Range theorem](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Pinned Go range membership](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L919-L949) · [Paired binary64 controls](../../../scripts/starlark/binary64/check.go)

## Direct byte ordering

Two directly reached `bytes` operands support `<`, `<=`, `>` and `>=`.
The first different **unsigned** byte decides; equal paired bytes leave a
proper prefix smaller, and identical payloads compare equal. NUL and invalid
UTF-8 are ordinary bytes. No input is decoded or converted to a string.
This matches [pinned Go `Bytes.CompareSameType`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1790-L1793),
which compares the original Go byte strings. Mixed `bytes`/non-`bytes`
ordering still raises a typed comparison fault; direct `==` and `!=` keep
their existing byte equality and type distinction. The recursive list,
tuple and dictionary comparison rules are unchanged.

[`BinaryOrder.compares_iff`](../../../Silmaril/Languages/Starlark/Lists/BinaryOrder/Thms.lean)
relates the indexed array scan to the unsigned first-difference and prefix
rules. [`Comparison.apply_bytesOrder`](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean)
keeps the entire reached state. The general expression correspondence and
lowering proof stage operands left to right, once each, before this test.

## Direct bytes repetition

Ordinary `bytes * int` and `int * bytes` evaluate left, then right, once
each. The operator accepts an exact integer, not a boolean, float, or text.
It keeps the octets in order without decoding or allocating a result heap
cell; NUL and malformed UTF-8 are ordinary payload bytes.

The shared `checkedRepeatCount` first returns zero for an empty payload,
even if the integer cannot fit in signed 32 bits. For nonempty bytes it
checks `[-2³¹, 2³¹ − 1]` *before* clamping nonpositive counts to zero.
Outside that interval it returns `repeatCountOutOfRange` with the original
integer. The exact product of byte count and nonnegative copies is computed
in `Nat` and checked against the inclusive **65,536-byte** ceiling before
any payload copying. The excessive-size error retains the exact product.
Pinned Go checks native multiplication overflow or a size of **at least
2³⁰**; Go accepts some larger results Lean rejects. The two typed Lean
faults are not projected to Go strings by `catch`.

`BinaryRepeat.Copies` describes the exact octet result or first count/size
fault in the reached state. Native, denotational and staged expression
execution share this contract: operand faults take precedence, and a
failed assignment leaves its destination unwritten, retaining the operand
effects and restoring the caller frame under staging. This does not admit
mixed or augmented multiplication, byte methods or item assignment.

[Octet and count judgment](../../../Silmaril/Languages/Starlark/Lists/BinaryRepeat/Thms.lean) ·
[Execution and staging](../../../Silmaril/Languages/Starlark/Functions/BinaryRepeat/Thms.lean) ·
[Pinned Go `bytesRepeat` and `stringRepeat`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1172-L1194)

## Binary bytes membership

For a `bytes` target, the [pinned Go rule](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1794-L1809)
accepts either a binary needle or an actual integer in `0..255`. An empty
binary needle matches every binary target, including an empty one; a
nonempty needle must be contiguous. An integer matches its one unsigned
byte, with no wrapping or coercion from bool or float. Invalid carrier or
integer width fails even for an empty target. Matching uses the exact bytes:
NUL and malformed UTF-8 are data, with no decoding or replacement.

Both operators evaluate the needle and target once, left to right, before
checking membership. An operand fault stops the operation; `not in` negates
only a successful Boolean. [`BinaryMembership.Contains`](../../../Silmaril/Languages/Starlark/Lists/BinaryMembership/Thms.lean)
relates the result to a contiguous factor or mathematical byte ordinal.
`Comparison.apply_bytesMembership` keeps the entire reached state, with
no checked heap allocation or iterator. Nonempty binary matching uses the
stock contiguous list search, with an early miss for an oversized needle;
this is not a claim about Go's search strategy or complexity.

`BinaryMembershipFixtures.lean` uses unchanged operands at
`bytes.star:99–101,104–107` in assignment wrappers without the `assert`/`load`
harness. No list or tuple element equality, dictionary keys, binary
iteration, ordering, rendering, or hashing follows from this rule.

## Dictionary equality

The spec requires equal item counts and matching key/value pairs. Resolved
`==` and `!=` read both dictionary cells in the heap reached after operand
evaluation, left before right. After checking the sizes, they walk the left
table in insertion order. Each step looks up the stored canonical key code
in the right table, then compares the reached values with one less depth level.
A missing key, unequal value or error ends the scan immediately. An earlier
mismatch can leave a cycle unread. Reversing the operands can expose that cycle
when the other insertion order puts it first. Aliased dictionary cells still
traverse their entries. The comparison reads no mutable state outside the
supplied heap and preserves the entire reached state.
[Spec][dicts] · [Pinned Go rules][go-dict-equal] · [Independent rules](../../../Silmaril/Languages/Starlark/Lists/Comparison/Operational/Defs.lean)

`looksUp_iff_findEntry` connects the operational key search to the table's
existing lookup. Under `UniqueKeyCodes`, `findEntry_some_iff_of_unique`
identifies the selected entry by membership and code equality, independent of
its position. The checked display append and subscript replacement or insertion
preserve unique codes. Normal insertion computes the code with `State.keyOf`.
Raw heap constructors supply their own table entries and tuple caches, so the
language interpretation assumes those entries have valid codes and unique
keys. Exact rule and denotation agreement also covers the first cached match
on raw tables. `equalAt_iff` lifts lookup agreement through bounded recursive
values, and `eval_iff_denote` covers operand effects, including a right operand
that mutates a value reachable from the left dictionary.
[Key and comparison theorems](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean) · [Lean checks](../../../Silmaril/Languages/Starlark/Lists/Comparison/Dictionary/Checks.lean)

Value comparison uses the enclosing budget minus one. Key selection uses the
canonical profile described below. Dictionaries support equality only.
[Dictionary lookup profiles](#dictionary-membership-and-lookup-profiles)

## Dictionary union

The ordinary expression `left | right` evaluates both operands once in
source order, reads their tables in the reached heap, and allocates one
mutable dictionary cell. Both operands may be frozen or actively iterated.
The rows and key codes already validated by dictionary construction supply
the union. The operation visits right rows in insertion order using
`putEntry`. An overlapping code keeps the left key object and its position
but takes the right value. New keys append in right insertion order.
The result shares the values, including mutable children and frozen
references. Two integer operands still use the signed bitwise operation.

`|=` between dictionaries checks the saved left cell's freeze and active
iterator guards before merging, even for an empty right table or self-union.
It edits that cell and returns the original address. The existing augmented
write-back runs only after that edit succeeds. For an indexed target, an
immutable outer receiver can reject the final store while keeping the inner
dictionary edit. A failed operand or the in-place guard retains the reached
state. Cold and preloaded controls exercise frozen inputs, and same-source
fixtures check mixed numeric keys, retained key bits, unequal hash
collisions, order, and shared children.

`unionEntries_keys` and `findEntry_unionEntries` state the exact key order
and replacement rules for unique right-side codes. The union preserves
unique left-side codes. The state lemmas describe the fresh allocation,
in-place edit, and unchanged heap on guard errors. The expression and
augmentation theorems give agreement after lowering and resolution.
[Dictionary spec][dicts] · [Union proofs](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [UTF-8 agreement](../../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Shared controls](../../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

The checked merge keeps canonical key equality and has no separate union
size cap. Its ordered table searches by cached code. Pinned Go inserts
the source rows into a hash table and recurses into same-hash keys with
its existing depth limit. Both Go union callers ignore an error returned
by `addAll`. The controls show that an overlap at ten nested tuple
levels leaves the old value and the earlier right insertion in Go, and
skips the remaining right suffix. The checked cache completes the overlap
and visits the suffix. The separate physical Go dictionary model remains
available for the lower-level hash and comparison behavior.
[Go fresh union](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L910-L916) · [Go in-place union](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L245-L261) · [Go insertion and prefix stop](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L357-L364) · [Lookup profiles](#dictionary-membership-and-lookup-profiles)

## Dictionary membership and lookup profiles

Resolved `in` and `not in` implement the checked canonical profile. After
both operands evaluate, the lookup reads the receiver, encodes the key with
`State.keyOf`, and selects the first matching entry. A successful lookup
reports presence or absence. An unhashable key is an error even on an empty
dictionary, and errors from reached heap reads propagate. `not in` negates
only a successful result. Membership leaves entry values unread, including
cycles. `dictionaryLookup_iff` proves agreement for the raw lookup, and
`containsAt_iff` and `eval_iff_denote` cover the Boolean operation and the
exact reached state. The spec identifies dictionary members as keys and
describes unhashable key use as a dynamic error. The checked profile applies
that error policy to membership, preserving the same key validation used
for indexed lookup.
[Spec membership][membership] · [Spec dictionary keys][dicts] · [Lookup rules](../../../Silmaril/Languages/Starlark/Lists/Comparison/Operational/Defs.lean)

Pinned Go `Get` hashes the query first, even for an empty table. It then
walks the selected bucket and its overflow chain in slot order, testing only
candidates with the same stored hash. Each reached candidate uses Go `Equal`
with the default comparison limit of ten, independent of any enclosing
dictionary value comparison. Hash or comparison errors exit raw `Get` with
`found == false`. Both Go mapping membership and dictionary equality discard
that error and observe a miss. Go's negated membership complements that miss.
Dictionary equality still propagates errors from the reached values of keys
that were found.
[Go lookup][go-key-lookup] · [Go depth check][go-depth] · [Go mapping membership][go-mapping-membership] · [Go dictionary equality][go-dict-equal]

Ten singleton tuple levels around a scalar can make Go report an absent key
that the canonical cache matches. With a cyclic value behind that key, Go
dictionary equality can return `False` while Lean reaches the value depth
error. The pinned controls also verify that the deeply nested keys built from
`0` and `2^32` have different canonical codes yet collide in Go. Raw Go `Get`
reaches a depth error on that unequal candidate, and membership observes a
miss. Full raw-lookup agreement needs Go's hash and bucket selection, including
its runtime-seeded string hash and candidate slot order.
[Go integer hash][go-int-hash] · [Go string hash][go-string-hash] · [Paired Go controls](../../../scripts/starlark/binary64/check.go)

`probesKeys_iff` stages an exact bounded key probe given an already selected
candidate order. Its key comparator covers scalars, strings and tuples of
those values. `probe_cached` identifies the normal canonical search as a
specialization of the ordered probe with the total code test. `lookupOrMiss`
preserves a hit and projects a raw error to a miss. The fixtures exercise
this projection for the deep-key cyclic-value case. Canonical equality and
membership still use cached keys. The standalone Go table computes
scalar and tuple hashes and scans the allocated primary and overflow
slots in order.
[Standalone table](starlark-go-dictionary.md)
[Theorems](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean) · [Lean fixtures](../../../Silmaril/Languages/Starlark/Lists/Comparison/Dictionary/Checks.lean)

The standalone table's abstraction theorems connect live dictionary reads
and assignments to this canonical denotation for coherent key profiles.
The proved scalar instance covers `None`, Booleans, integers and binary64.
The two profiles select the same stored entry or miss. Assigning a fresh
key appends it, and assigning through an alias keeps the original key and
position. The theorem covers the reached canonical heap update and
physical insertion through growth. Canonical lookup still uses its key
cache. For ten-level tuple keys the cache can decide a hit or miss where
the physical scan reaches a depth error.
[Abstraction and limits](starlark-go-dictionary.md#agreement-with-canonical-dictionary-operations) · [Lean controls](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Abstraction/Checks.lean)

The read observation permits frozen dictionaries. The successful
assignment proof requires an unfrozen cell with no active iterator and
coherent key reads in the reached heap. The mutation guard theorem below
connects rejection in the two backends. Bounded scalar-leaf tuples now
admit a shared profile. It checks each live field against the cached
bracketed code, and the ten-node read budget suffices for any reached
key comparison. The profile preserves earlier observations across heap
extension and is unchanged by dictionary-cell writes. The canonical
lookup and guarded assignment theorems apply to the admitted tuples.
An explicit process-seeded hash observation extends the same bridge to
valid UTF-8 string keys and tuples with string leaves. Equality uses the
exact bytes, and the physical table and proofs use one observation for
the lifetime of the table. The tuple budget and retained-key guarantees
also apply with text. Callable keys and backend integration remain
separate.
[Tuple coverage and frame conditions](starlark-go-dictionary.md#bounded-tuple-coherence) · [Seeded text profile and oracle limits](starlark-go-dictionary.md#seeded-text-coherence)

## Dictionary keys and order

Dictionary displays evaluate each key and then its value. The pair is checked
for admissibility and duplicates before evaluating the next pair. A subscript
write inserts a missing key at the end or updates the value in place, keeping
the original key and position. A missing subscript read fails.
`putEntry_keys` proves the resulting order of keys for both insertion and
replacement. The model uses an ordered list of entries.
[Dictionary expressions][displays] · [Dictionaries][dicts] · [Theorems](../../../Silmaril/Languages/Starlark/Lists/Thms.lean)

Key comparison uses tagged leaves and structural tuple contents. A tuple's
cached encoding brackets its admitted field encodings. Separately allocated
tuples with equal contents in that profile hit the same entry. Boolean and
numeric keys are distinct. List and dict keys are rejected even when frozen,
matching pinned starlark-go. Public raw heap constructors can supply malformed
key caches; the normal expression evaluator computes them on allocation.
[Lists][lists] · [Hashing][hashing] · [Pinned oracle][go]

### Direct binary keys

A direct `bytes` dictionary key uses a distinct canonical tag and the original
byte array. Empty payloads, NUL and invalid UTF-8 participate in exact byte
comparison. An ordinary or raw-string key with identical octets is still a
different key. Display duplicates fault after both operands of the duplicate
pair run; assignment and `update` replace only the value at the original
position. Subscripts, membership, `get`, `setdefault`, `pop` and the checked
dictionary constructors and merges share this key policy. Frozen lookups
still work; edits retain the usual frozen and active-iterator guards.

[Encoding and exact-state rules](../../../Silmaril/Languages/Starlark/Lists/BinaryKey/Thms.lean) ·
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/BinaryKeyChecks.lean)

This does not admit binary leaves in tuple key caches, binary values in
recursive equality, set keys, or binary keyword names. Go's table hash
shares the string hash implementation, but compares key types and contents
after a hash match. The canonical dictionary uses no numeric hash word.
The [physical table model](starlark-go-dictionary.md#seeded-text-coherence)
and the public `hash(bytes)` builtin are separate.

## Dictionary mutation guards

`denote_setIndex` fixes the source order as right-hand side, receiver,
key, then mutation. Source failures keep the reached state, including an
uninitialized receiver after right-hand-side evaluation or a key error
before a frozen write. Once the operands succeed, `writeDict` reads the
receiver cell, checks freeze, checks active iteration, and validates the
key. Freeze takes precedence over iteration. A guard or key-validation
error leaves the dictionary and reached canonical state intact.
[Canonical guard and order theorems](../../../Silmaril/Languages/Starlark/Lists/GoDictionary/Guards/Thms.lean) · [Paired controls](starlark-go-dictionary.md#mutation-guards-and-allocation)

`setIndex_lockstep` applies after the operands evaluate. It relates
scalar insertions and replacements, guard rejection, and shared
unhashable list, dictionary and range keys. The same guard relation
also covers writes with admitted bounded tuple keys. An unallocated Go table can
represent a live empty canonical cell. Go may allocate that storage
during a failed assignment, while the live rows stay related. A missing
canonical binding or heap cell reports its own error. An active iterator
on a mutable cell agrees with a positive Go count. Frozen iterator counts
can differ because freeze wins over iteration. Display insertion has its
own key-validation and duplicate rule, and direct deletion is proved as
a standalone Go operation.
[Go guard policy](starlark-go-dictionary.md#mutation-guards-and-allocation)

## Reachable freezing

`State.freeze` is a host operation supplied with root values. It represents
the freezing part of publication. Module initialization and root selection are
outside this API. The reachable graph follows list and tuple elements and both
keys and values of dictionary entries. The implementation finds each selected
address at most once. Shared references, self-cycles, and cycles across
collection kinds all use this reachability policy. The heap keeps all addresses
and contents, and previously frozen cells stay frozen. Unreachable mutable
cells stay mutable. Reads continue to work through any alias.
[Freezing][freeze] · [Freeze definitions](../../../Silmaril/Languages/Starlark/Lists/Freeze/Defs.lean)

`freezes_iff_freeze` independently characterizes the operation by live graph
reachability and the pointwise update on the original heap, for every finite
heap. `keyOf_freeze` proves that freezing preserves key eligibility and
encodings. `editCell_frozen` proves that a frozen cell rejects an edit with
its incoming state intact.
[Theorems](../../../Silmaril/Languages/Starlark/Lists/Thms.lean)

## Iteration and control

A loop evaluates its iterable once. Lists and tuples capture their elements
and dictionaries capture their insertion-ordered keys. These collections
register their addresses on the iterator stack. A range uses a cursor
with its current integer, stride and remaining count. It has no heap address
to guard and produces elements on demand. List edits and dictionary
writes reject an active mutable address, so the guard applies through all
aliases. The frozen check retains priority over the active check. List
index validation precedes the write guard. Dictionary writes check
mutability before validating key admissibility, as in the Go oracle. The stack
has one entry per active iterator, including repeated entries for the same
object. Continue retains the entry until loop exit. Exhaustion, break, return
and error release the entry while retaining effects already performed. Nested
loops restore their incoming stack. The suite evaluator recurses on syntax
and the shared cursor evaluator recurses on the remaining count. Neither takes
execution fuel or bounds nesting.
[Iteration][iteration] · [For statements][for] · [Break and continue][break]

`eval_iff_denote` and `runs_iff_denoteSuite` prove exact agreement between the
respective denotations and independent big-step rules on success and failure,
including the resulting state. `cursor_eq_of_runs` and `cursor_runs_denote`
provide both directions of cursor agreement. The rules share cursor advancement
and lexical and heap primitives, and independently order their premises.
`iterators_denoteSuite` proves
restoration of the original iterator stack for every suite exit.
`editCell_iterating` states the active-iterator mutation guard.
[Expression rules](../../../Silmaril/Languages/Starlark/Lists/Operational/Defs.lean) · [Suite rules](../../../Silmaril/Languages/Starlark/Lists/Iteration/Operational/Defs.lean) · [Suite theorems](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean)

## Reproduction

```sh
lake build --wfail +Silmaril.Languages.Starlark.Checks +Silmaril.Languages.Starlark.Lists.Checks \
  +Silmaril.Languages.Starlark.Lists.Iteration.Checks +Silmaril.Languages.Starlark.Lists.DictionaryChecks \
  +Silmaril.Languages.Starlark.Lists.Comparison.Checks \
  +Silmaril.Languages.Starlark.Lists.Comparison.Dictionary.Checks
```

The kernel-checked fixtures cover addresses and aliasing, transitive freezing,
cycles, indexing and mutation failures, tuple keys, duplicate-key evaluation
order, insertion order, and iterator guards and cleanup. The Go fixtures use
`Program.Init` to observe state before publication and freeze selected roots.
Host appends and dictionary writes after a failed Starlark call test cleanup.
The reference is starlark-go at commit
`4f4267fb140d1e8b91c9bce55cee2f809e8840dd` with default syntax options. The
huge-index case compares failure only because Go reports its 32-bit conversion
limit.
[Lean fixtures](../../../Silmaril/Languages/Starlark/Lists) · [Go fixture](../../../examples/starlark/list-store/check.go) · [Pinned oracle][go]

Run the Go fixture from the public oracle checkout using Go 1.25 or newer.
Start these commands from the Silmaril repository root.

```sh
fixture="$(pwd)/examples/starlark/list-store/check.go"
oracle="$(mktemp -d)"
git clone https://github.com/google/starlark-go.git "$oracle"
git -C "$oracle" checkout --detach 4f4267fb140d1e8b91c9bce55cee2f809e8840dd
(cd "$oracle" && go run "$fixture")
```

## Remaining work

- **Functions.** User function objects, lexical cells, calls
  and declaration-based recursion checks extend this store. The call profile
  includes definition-time defaults, keyword-only parameters and both
  argument expansions and calls inside collection loops. Resolved nested
  call lowering covers call-free collection atoms, with general embedding
  into collection expressions still open.
  [Lexical calls](starlark-functions.md) · [Functions][functions]
- **Collection operations.** General equality and ordering, `hash`,
  byte operators and slicing, other methods, augmented forms beyond
  [indexed augmentation](starlark-functions.md#indexed-augmented-subscript-assignment),
  destructuring with subscript or field leaves,
  general comprehension expression positions,
  and other iterable types remain open. The supported
  collection truth tests apply in the resolved suite conditional.
  [Checked sequence concatenation and repetition](starlark-frontend.md#sequence-concatenation-and-repetition)
- **Module initialization and loading.** The finite manifest loads modules
  in their own lexical frames, freezes successful publication roots and
  preserves heap identities in the cache. Effectful host resolution and
  concurrency remain open. [Module loader](starlark-modules.md) · [Module execution][modules]
- **Source front end.** Parsing, shared Python and Starlark syntax resolution,
  and the Lean quotation macro remain open.

[spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md
[lists]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#lists
[tuples]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#tuples
[dicts]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionaries
[comparisons]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#comparisons
[membership]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#membership-tests
[displays]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionary-expressions
[identity]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#identity-and-mutation
[index]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#subscript-expressions
[assign]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#assignments
[freeze]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#freezing-a-value
[iteration]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#iteration
[for]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#for-statements
[break]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#break-and-continue
[hashing]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#hashing
[functions]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#functions
[modules]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#module-execution
[loading]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#load-statements
[go]: https://github.com/google/starlark-go/tree/4f4267fb140d1e8b91c9bce55cee2f809e8840dd
[go-list-compare]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1035-L1051
[go-slice-compare]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1053-L1075
[go-tuple-has]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1175-L1183
[go-depth]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1509-L1550
[go-dict-equal]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L921-L951
[go-key-lookup]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L177-L201
[go-mapping-membership]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1030-L1048
[go-int-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L183-L193
[go-string-hash]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L431-L450
