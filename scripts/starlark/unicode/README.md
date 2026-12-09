# Starlark character classifier provenance

Go 1.25.14 uses Unicode 15.0.0. The generator enumerates valid Unicode
scalars through `unicode.IsLetter` and `unicode.IsDigit`, groups adjacent
accepted scalars into inclusive intervals, and recursively places each
median interval at the top of its subtree. Lean consumes the checked-in tree.
The generated source SHA-256 is
`50f5eadaa9cca530561fa2daf1453ee2fd5b5a5b0934a869c19ff3e5363a31f3`.
[Pinned Go tables](https://github.com/golang/go/blob/go1.25.14/src/unicode/tables.go) · [Letter implementation](https://github.com/golang/go/blob/go1.25.14/src/unicode/graphic.go) · [Decimal Digit implementation](https://github.com/golang/go/blob/go1.25.14/src/unicode/digit.go) · [Unicode 15.0.0](https://www.unicode.org/versions/Unicode15.0.0/)

Run from the repository root with Go 1.25.14 and the repository Lean
toolchain. Both Go drivers check the exact Go and Unicode versions.
The Go oracle runs the actual bound methods at Starlark-Go revision
`4f4267fb140d1e8b91c9bce55cee2f809e8840dd` and separately checks each
result against its standard-library classifier. The Lean driver checks
the scalar classifier against the corresponding singleton-string scan.
Each output byte records `isalpha` in bit 0, `isdigit` in bit 1, and
`isalnum` in bit 2 for one Unicode scalar in ascending order. Surrogate
code points are skipped.
[Pinned Starlark-Go methods](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1563-L1604)

```bash
set -euo pipefail
starlark_repo=$PWD
starlark_unicode_check=$(mktemp -d)
trap 'rm -rf "$starlark_unicode_check"' EXIT
go run scripts/starlark/unicode/generate.go > "$starlark_unicode_check/Tables.lean"
cmp "$starlark_unicode_check/Tables.lean" \
  Silmaril/Languages/Starlark/Functions/Builtins/StringCharacter/Unicode/Tables.lean
lake build --wfail +Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/starlark/unicode/Classifier.lean \
  "$starlark_unicode_check/lean.bin"
git init -q "$starlark_unicode_check/oracle"
git -C "$starlark_unicode_check/oracle" fetch -q --depth 1 \
  https://github.com/google/starlark-go.git 4f4267fb140d1e8b91c9bce55cee2f809e8840dd
git -C "$starlark_unicode_check/oracle" checkout -q --detach FETCH_HEAD
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/oracle.go"
) > "$starlark_unicode_check/go.bin"
test "$(wc -c < "$starlark_unicode_check/go.bin")" -eq 1112064
cmp "$starlark_unicode_check/go.bin" "$starlark_unicode_check/lean.bin"
```

The binary search theorem proves membership in the generated intervals.
The exhaustive experiment checks the correspondence of those intervals
and the bound method results to the pinned Go reference.

## Casing predicates

The same pinned generator's `case` mode uses Go 1.25.14's Unicode
15.0.0 classification, simple upper/lower identity, and SimpleFold
identity. Each interval has a five-bit mask. Bits 0, 1, and 2 record the
fold-cased witness, change under simple lowercase, and change under
simple uppercase respectively. Bits 3–4 identify the title transition
class. The values 0, 1, 2, and 3 mean boundary, starter, lowercase
continuation, and remaining uppercase respectively. The generator
coalesces adjacent equal masks and omits the zero default. It records
identity observations without storing mapping targets. The generated
source SHA-256 is
`619948646bdb31efb1bfbb8389693c8275341de168b8bc6f04863f9d7330cd2a`.
[Go Unicode implementation](https://github.com/golang/go/blob/go1.25.14/src/unicode/letter.go) · [Pinned Starlark-Go method rules](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1605-L1684)

Run the following in the same shell after the setup and verification
above. Each pair of bytes represents one Unicode scalar in ascending
order, skipping surrogates. The first byte is its observation mask. The
second byte records actual predicate outputs, from bit 0 to bit 7 in
this order, where `S` is the singleton.

| Bit | Call |
|---|---|
| 0 | `S.islower()` |
| 1 | `S.isupper()` |
| 2 | `S.istitle()` |
| 3 | `("a" + S).islower()` |
| 4 | `("A" + S).isupper()` |
| 5 | `("A" + S).istitle()` |
| 6 | `(S + "B").istitle()` |
| 7 | `("A" + S + "b").istitle()` |

The prefixed lower and upper calls supply a known fold-cased witness.
The three title contexts distinguish boundaries, starters, continuations
and unconditional rejection.

```bash
go run scripts/starlark/unicode/generate.go case > "$starlark_unicode_check/CaseTables.lean"
cmp "$starlark_unicode_check/CaseTables.lean" \
  Silmaril/Languages/Starlark/Functions/Builtins/StringCase/Unicode/Tables.lean
lake build --wfail +Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/starlark/unicode/CasePredicates.lean \
  "$starlark_unicode_check/lean-case.bin"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/oracle-case.go"
) > "$starlark_unicode_check/go-case.bin"
test "$(wc -c < "$starlark_unicode_check/go-case.bin")" -eq 2224128
cmp "$starlark_unicode_check/go-case.bin" "$starlark_unicode_check/lean-case.bin"
```

## Simple mappings

Go 1.25.14 unicode.ToLower, unicode.ToUpper and unicode.ToTitle are enumerated for every valid scalar as signed mapping deltas in labelled intervals. The generator checks that every target remains a valid scalar. The Go mapping oracle calls all four pinned methods for each scalar and compares the one-scalar result with the standard-library target.

## String `elems` bytes

The Go driver checks raw indexed and iterator bytes and uses the checked
Lean source fixture to compare materialization, indexing, type, truth,
equality and key lookup with pinned Starlark-Go. Run in the same shell
after the pinned checkout procedure above.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.StringElemsChecks
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/ElemsFixture.lean > "$starlark_unicode_check/elems.star"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/elems-oracle.go" "$starlark_unicode_check/elems.star"
)
```


The consumer controls execute the exact UTF-8 sources checked by Lean.
The Go oracle uses `Program.Init` so it can check the reached globals on
error and verify that a list guard was released after a nested unpack
failure. The join control checks raw-fragment reassembly.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.StringElemsCursorChecks
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/ElemsCursorFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/elems-cursor-oracle.go" "$starlark_unicode_check"
)
```


## Raw string `join`

The same-source join controls compare exact bytes, including results that
remain invalid UTF-8, and inspect reached operand effects and Go iterator
cleanup after a type fault. The over-cap source succeeds in Go and reaches
the checked size error in Lean.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.RawStringJoinChecks
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/RawJoinFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/raw-join-oracle.go" "$starlark_unicode_check"
)
```

## String format

The same exported files exercise field selection, conversions, reached
effects and exact output bytes. The Go driver checks the raw fragments
and amd64 selector arithmetic. The CPython driver runs the common syntax
and checks the specified differences without rewriting source.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.StringFormatChecks
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/FormatFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/format-oracle.go" "$starlark_unicode_check"
)
python3 scripts/starlark/unicode/format-cpython.py "$starlark_unicode_check"
```

## String quoting

The printability tree contains 711 inclusive intervals generated from
Go 1.25.14's `strconv.IsPrint` over all Unicode 15.0.0 scalars. Its source
SHA-256 is `256263e5f4f5bb1b3332114a6751404ab979e8c0dc0dd5cb8beb578a06174103`.
The proof checks tree ordering and proves the runtime search agrees with
interval membership. The external oracle compares exact output bytes to
pinned Starlark-Go's bound `!r` and `syntax.Quote`.
[Go printability implementation](https://github.com/golang/go/blob/go1.25.14/src/strconv/quote.go#L519-L564) · [Go printability tables](https://github.com/golang/go/blob/go1.25.14/src/strconv/isprint.go) · [Starlark-Go quoting](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/quote.go#L236-L312)

Each binary record holds a one-byte length followed by its quote.
Records enumerate all valid Unicode scalars, all two-byte inputs in
lexicographic order, and three longer malformed inputs. The source
controls separately run direct and saved calls, mixed byte runs and raw
templates, and check the result cap and precedence of a later missing
field over the size fault.

```bash
go run scripts/starlark/unicode/generate.go print > "$starlark_unicode_check/PrintTables.lean"
cmp "$starlark_unicode_check/PrintTables.lean" \
  Silmaril/Languages/Starlark/Functions/Builtins/StringQuote/Unicode/Tables.lean
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.StringQuoteChecks \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/QuoteFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/quote-oracle.go" "$starlark_unicode_check"
)
cmp "$starlark_unicode_check/lean-quotes.bin" "$starlark_unicode_check/go-quotes.bin"
```

## Stock repr and str

The same UTF-8 modules check direct and saved calls, lexical shadowing,
exact bytes for Unicode and raw strings, and reached argument effects.
Their fault controls distinguish expansion, keywords, arity, and value
rendering. The host-only identity probe passes a raw string larger than
the checked source construction cap to `str`.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.StringRenderChecks \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/RenderFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/render-oracle.go" "$starlark_unicode_check"
)
```

### Acyclic list and tuple text

The oracle runs unchanged stock-call modules and compares exported bytes
for nested lists/tuples, singleton commas, scalar floats and quoted raw
string elements. A list referenced twice in one tuple is printed both
before and after it is mutated during argument evaluation. The cycle
controls compare Go's actual spelling through tuple and list edges with
the checked active-path fault, not with a fabricated text result. Both
systems reach the same operand effects. Separate controls distinguish
argument faults, an unsupported leaf before a later cycle and byte
preflight, and checked-only depth, traversal work, quote work, and byte
limits. The same recursive spelling in percent and brace fields has a
separate oracle below.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.AggregateTextChecks \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Thms
aggregate_dir="$starlark_unicode_check/aggregate-text"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/AggregateTextFixtures.lean "$aggregate_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/aggregate-text-oracle.go" "$aggregate_dir"
)
```

### Aggregate interpolation fields

Unchanged source compares exact `%s`/`%r` and brace default/`!s`/`!r`
outputs, including named fields, raw bytes, tuple punctuation, alias
mutation during operand preparation, and the 65,535/65,536/65,537-byte
boundaries. The larger output combines individually fitting fields.
Other controls put an oversized field or aggregate quote charge before
later faults, check percent surplus and brace spec/selection priority,
and distinguish active-path cycles from aliases. Checked-only depth,
traversal work, quote work, output size, excluded leaves and cycles are
reported separately from the actual Go result on the same source.

The dictionary cases cover stock and field text, insertion order across
Go table growth, original-key spelling on numeric overwrite, deletion
and reinsertion, raw tuple keys, nested values, and mutation through
aliases. Mixed list/dictionary/tuple paths exercise both cycle errors.
Other cases test key-before-value and entry fault order, depth, repeated
traversal through aliases, quote charges on both keys and values, and the
byte boundary.
The Go-only set audit checks insertion order, duplicate insertion,
remove/reinsert, and the empty spelling; it does not establish Lean set support.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.AggregateFieldChecks \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Thms
field_dir="$starlark_unicode_check/aggregate-fields"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/AggregateFieldFixtures.lean "$field_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/aggregate-field-oracle.go" "$field_dir"
)
```

### Ordered set storage

The Lean fixture reads detached member storage and exports each member's
bytes using the existing scalar/tuple renderer; it does not render a set.
The unchanged Go source verifies the same ordered member bytes after
numeric and nested tuple duplicates, alias removal, a missing discard,
reinsertion, and growth. The oracle checks Go-only wrapper text (including
`set([])`), nested and interpolation text, and fault/effect cases. The
zero-options resolver gate, legacy Go default, and absence of the Lean
universal in the default profile are checked separately.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Lists.GoSet.Thms \
  +Silmaril.Languages.Starlark.Lists.GoSet.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Defs
set_dir="$starlark_unicode_check/ordered-set"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/OrderedSetFixtures.lean "$set_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/ordered-set-oracle.go" \
    "$set_dir" "$starlark_repo/scripts/starlark/unicode/ordered-set.star"
)
```

### Host set heap

The Lean fixture calls the certified post-operand allocator directly,
then reads its fresh set cells. It compares ordered scalar-member bytes
against unchanged source under pinned Go's explicit `Set: true` option,
not against a Lean source constructor or whole-set rendering. Separate
controls audit Go argument/keyword precedence, freeze and active-iterator
errors, retained effects, and the checked-only input and key limits. Both
default profiles still reject the stock universal, but accept a lexical
binding named `set`.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms \
  +Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Defs
set_heap_dir="$starlark_unicode_check/set-heap"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetHeapFixtures.lean "$set_heap_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-heap-oracle.go" \
    "$set_heap_dir" "$starlark_repo/scripts/starlark/unicode/set-heap.star"
)
```

### Opt-in source set constructor

Lean runs the checks with `profile := { set := true }`. The fixture passes
exactly the same UTF-8 source bytes to pinned Go with modern `Set: true`.
It compares the ordered individual member bytes via host observations,
including representative retention and growth, not the text of a set.
The controls check default rejection, lexical shadowing, alias identity,
argument order, first faults, and retained effects. Go accepts several
inputs outside the checked projection/key/occurrence profile. On faults,
Go's partial globals are inspected only for effects; Lean returns no
published module and no partially assembled set.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_constructor_dir="$starlark_unicode_check/set-constructor"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetConstructorFixtures.lean "$set_constructor_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-constructor-oracle.go" \
    "$set_constructor_dir"
)
```

### Read-only set membership

The same UTF-8 sources run with stock `set` explicitly enabled in Lean
and pinned Go. The oracle compares exact exported bytes for hits and
misses, both operators, signed zero and exact int/float aliases, Booleans,
NaN and infinities, reached aliases, and a 1,024-member lookup. It checks
shared diagnostics and operand effects separately from checked-only key
restrictions. Zero-options rejection and ordinary membership through a
shadowing `set` binding exercise both profiles. Lean-only guards cover
frozen and active cells, typed reads, malformed members, and the snapshot
bound; Go's partial globals are used only to observe effects on failure.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms \
  +Silmaril.Languages.Starlark.Lists.GoSet.Membership.Thms
set_membership_dir="$starlark_unicode_check/set-membership"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetMembershipFixtures.lean "$set_membership_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-membership-oracle.go" \
    "$set_membership_dir"
)
```

### Bounded set iteration

The same UTF-8 sources run with `Set: true`. Compare exact bytes and
ordered effects for empty and grown sets, preserved numeric representatives,
nested alias cursors, `continue`, `break`, early return, revisiting a set,
list and dictionary comprehension clauses, a 1,024-member loop, and a host
call on the published frozen set. Shared faults cover operand, target,
nested body and comprehension exits. A list-extension control demonstrates
the checked cutoff; Go accepts that same source. Default/zero-option
rejection and lexical shadowing protect the existing profile. Lean-only
checks observe exact nested guard stacks, frozen reads and setup faults.
Go-only probes check active/frozen guards and retirement by observing a
duplicate insertion on unsealed sets; they do not imply checked mutation
support.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_iteration_dir="$starlark_unicode_check/set-iteration"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIterationFixtures.lean "$set_iteration_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-iteration-oracle.go" \
    "$set_iteration_dir"
)
```

### Bound `set.add`

Pass unchanged UTF-8 sources with `Set: true` to the pinned oracle. Compare
exact exported bytes, call order and reached effects for first-class methods,
aliases, edits to an unrelated set during iteration, numeric duplicates,
iteration and rendering after edits, and duplicate insertion at capacity.
Shared faults cover callee and argument evaluation, keywords and arity,
unhashable keys and active iteration; the published method controls check
frozen priority and freezing through a method-only reference. Go's partial
globals are only evidence of reached effects; checked modules do not publish
on error. Text keys and fresh insertion past 1,024 members are checked-only
refusals; the host freeze-during-iteration probe is Go-only.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetAddChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Add.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_add_dir="$starlark_unicode_check/set-add"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetAddFixtures.lean "$set_add_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-add-oracle.go" "$set_add_dir"
)
```

### Bound `set.discard`

Compare unchanged UTF-8 sources with `Set: true`: hit and absent `None`,
first/middle/last removal in a grown set, numeric aliases, retained survivor
order, re-add at the tail, alias and method identity, empty and full-capacity
sets, and iteration, comprehensions and rendering after edits. Shared faults
cover callee and argument order, wrong arity, keywords, unhashable keys even
on empty sets, and active/frozen priority even on a miss. A nested argument
edit persists on a later argument fault. Go's partial globals only witness
reached effects. Text/tuple queries and malformed/oversized host snapshots
are checked-only refusals; freezing while a Go host iterator is active is
not part of the checked source profile.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetDiscardChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Discard.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_discard_dir="$starlark_unicode_check/set-discard"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetDiscardFixtures.lean "$set_discard_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-discard-oracle.go" "$set_discard_dir"
)
```

### Bound `set.remove`

Pass unchanged sources with `Set: true`. Compare bytes for in-place hits,
saved methods and aliases, `*`/`**` calls, survivor order, re-add at the tail,
and iteration, membership and rendering after edits. Shared diagnostics and
reached effects include the exact value-free `remove: missing key` on all
admitted scalar families, keyword/arity and guard priority, and a nested
argument edit that persists on a later miss or other argument fault. The
fixtures distinguish the shared hashing failure on a drained initialized
set from Go's uninitialized-table miss for a list key. That miss, and Go's
text/tuple misses, do not override the checked profile's refusals.
Malformed/oversized host snapshots are checked-only controls. Freezing
an already active host iterator is Go-only.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetRemoveChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Remove.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_remove_dir="$starlark_unicode_check/set-remove"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetRemoveFixtures.lean "$set_remove_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-remove-oracle.go" "$set_remove_dir"
)
```

### Bound `set.clear`

Compare unchanged sources with `Set: true`: zero-argument and empty-spread
calls, saved receivers and aliases, in-place clear and repeated clear, fresh
order after refilling, rendering, iteration and comprehensions, and a full
1,024-member receiver. Faults cover receiver/argument effects, keyword vs
arity, empty receiver arity, active nested aliases, and checked/Go retained
initialization controls using `remove` after clear. Frozen virgin and
previously emptied bound receivers succeed; frozen/active nonempty ones
fault. Host probes distinguish bound empty clear from Go's `Set.Clear`
and label wider Go tables and rejected checked host snapshots separately.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetClearChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Clear.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_clear_dir="$starlark_unicode_check/set-clear"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetClearFixtures.lean "$set_clear_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-clear-oracle.go" "$set_clear_dir"
)
```

### Bound `set.pop`

Compare unchanged sources with `Set: true`: zero-argument and empty-spread
calls, saved receivers and aliases, repeated pop in insertion order, stored
numeric representatives, refill, rendering, comprehensions and the
1,024-member boundary. Fault cases cover callee and argument effects,
keyword/arity priority, empty virgin and drained receivers, and nested and
comprehension guards. Host checks cover frozen and active priority even on
empty sets; original NaN and negative-zero words, and wider/tuple receivers
accepted only by Go are separate controls. Checked host fixtures also cover
malformed snapshots and no partial result or edit on refusal.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetPopChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Pop.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_pop_dir="$starlark_unicode_check/set-pop"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetPopFixtures.lean "$set_pop_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-pop-oracle.go" "$set_pop_dir"
)
```

### Bound `set.union`

Compare unchanged sources with `Set: true`: zero-operand copies, one reached
operand (including self-union), prior argument effects on both snapshots,
fresh mutation independent of saved receivers and aliases, overlapping
scalar representatives, iteration, and the 1,024-member boundary. Frozen
and active operands and exact NaN/signed-zero words have host controls.
The differential labels Go's wider successful calls and the two-operand
Go diagnostics separately from checked arity, iterable, and cap refusals.
Checked host cases cover malformed cells and per-input caps.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetUnionChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_union_dir="$starlark_unicode_check/set-union"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetUnionFixtures.lean "$set_union_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-union-oracle.go" "$set_union_dir"
)
```

### Bound `set.intersection`

Compare unchanged sources with `Set: true`: reverse operands to test order
and distinguish equal numeric representatives; test saved aliases, earlier
operand effects, self and empty results, active and frozen inputs, mutable
fresh results, and the 1,024-member boundary. The oracle separately labels
wider list success and wider faults (including a late unhashable value
following a hit). Go host probes verify exact right-side float words and
iterator cleanup, and exercise wider inputs that checked host tests refuse.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIntersectionChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_intersection_dir="$starlark_unicode_check/set-intersection"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIntersectionFixtures.lean "$set_intersection_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-intersection-oracle.go" "$set_intersection_dir"
)
```

### Bound `set.difference`

Compare unchanged sources with `Set: true`: reverse operands, test equal
keys with distinct representatives, assert stable receiver survivors,
exercise self-difference and a fresh copy with an empty operand, and check
active/frozen inputs, saved aliases, prior effects and the 1,024-member
boundary. Wider list probes distinguish a clone of an empty receiver
(including one previously cleared) from a clone drained by this call.
Host probes verify exact surviving NaN/signed-zero words, guards and wider
Go inputs; checked host cases cover typed, malformed and oversized inputs.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetDifferenceChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_difference_dir="$starlark_unicode_check/set-difference"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetDifferenceFixtures.lean "$set_difference_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-difference-oracle.go" "$set_difference_dir"
)
```

### Bound `set.symmetric_difference`

Compare unchanged sources with `Set: true`: disjoint, overlapping, reversed,
self, and empty operands; removal of equal but differently represented keys;
original surviving representatives; independent results, saved receivers, and
active/frozen inputs. Boundary probes distinguish the 1,024-member final
result cap from both input caps and from a temporary Go toggle count of
1,025. The oracle labels wider iterable and capacity cases separately,
including repeated toggles and ignored insertion errors on an empty clone.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetSymmetricDifferenceChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_symmetric_dir="$starlark_unicode_check/set-symmetric-difference"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetSymmetricDifferenceFixtures.lean "$set_symmetric_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-symmetric-difference-oracle.go" "$set_symmetric_dir"
)
```

### Bound `set.issuperset`

Pinned `Set: true` leaves `isdisjoint` absent. The fallback oracle compares
unchanged `issuperset` sources for empty, self, reversed, active and frozen
operands and scalar aliases. Host probes check both input caps, preserved
iterator guards and exact surviving input words. Wider list probes distinguish
a miss that hides a later hash fault from a fault before the miss. Checked
sets validate both snapshots in full, then short-circuit the Boolean scan.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetSupersetChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Superset.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_superset_dir="$starlark_unicode_check/set-issuperset"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetSupersetFixtures.lean "$set_superset_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-issuperset-oracle.go" "$set_superset_dir"
)
```

### Bound `set.issubset`

Pinned Go compares unchanged sources for empty, aliased, reversed, frozen
and active operands, differently stored equal keys and the 1,024-member
boundary. Wider lists show distinct-match counting, continued scanning
past misses, hash faults before coverage and ignored hash faults after
coverage. A host iterator traces the extra `Next` after coverage and
contrasts virgin and cleared empty receivers. Those are Go-only controls;
checked full-snapshot validation is tested separately.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetSubsetChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Subset.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_subset_dir="$starlark_unicode_check/set-issubset"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetSubsetFixtures.lean "$set_subset_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-issubset-oracle.go" "$set_subset_dir"
)
```

### Bound `set.update`

Pinned Go compares unchanged sources for zero, empty, aliased and saved
receivers, duplicate guards, append order, exact stored representatives,
and active/frozen inputs. Wider inputs show Go retaining an earlier
insertion on a later hash, type, or self-guard fault. Checked-only probes
exercise both snapshot caps and atomic refusal at the final receiver cap;
Go-only probes exercise uncapped sets and iterator retirement.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks \
  +Silmaril.Languages.Starlark.Lists.GoSet.Update.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_update_dir="$starlark_unicode_check/set-update"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetUpdateFixtures.lean "$set_update_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-update-oracle.go" "$set_update_dir"
)
```

### Ordinary set subtraction

Compare the pinned method table and absent names, then use unchanged
`left - right` sources to check operand effects and fault priority, ordered
survivors, aliases, fresh mutable results, active/frozen operands, and the
scalar snapshot bounds. Mixed types fault. Named set `-=` has its own
corpus below.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetMinusChecks \
  +Silmaril.Languages.Starlark.Lists.Thms +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_minus_dir="$starlark_unicode_check/set-minus"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetMinusFixtures.lean "$set_minus_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-minus-oracle.go" "$set_minus_dir"
)
```

### Ordinary set union

Compare unchanged `left | right` sources for effect order and fault priority,
left representative retention, right-only append order, fresh allocation,
frozen/active/aliased inputs, and the 1,024-member limits. Integer and
ordered dictionary `|` are positive controls; mixed types still fault.
A final result of 1,025 is a wider Go control. Named set `|=` has its own
corpus below.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetPipeChecks \
  +Silmaril.Languages.Starlark.Lists.Thms +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_pipe_dir="$starlark_unicode_check/set-pipe"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetPipeFixtures.lean "$set_pipe_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-pipe-oracle.go" "$set_pipe_dir"
)
```

### Ordinary set intersection

Compare unchanged `left & right` sources for effect order, mixed type
faults, reversed operands, right-hand representatives, and fresh results
from frozen, active, and aliased operands. Integer `&` is a positive
control. Host probes check stored float words in both orientations and
label uncapped Go snapshots separately from checked-only refusal. Go's set
`&=` has its own named-target corpus below.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetAmpChecks \
  +Silmaril.Languages.Starlark.Lists.Thms +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_amp_dir="$starlark_unicode_check/set-amp"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetAmpFixtures.lean "$set_amp_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-amp-oracle.go" "$set_amp_dir"
)
```

### Ordinary set symmetric difference

Compare unchanged `left ^ right` sources with the bound method in both
orientations, including disjoint and aliased inputs. Check cancellation
of numeric aliases, signed zeros and NaNs, exact survivor words and order,
frozen and active inputs, integer XOR, and effect/fault priority. Wider Go
controls include snapshots or final results of 1,025. The
shared cap test allows a transient Go size of 1,025 when the final result
fits the checked limit of 1,024.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetXorChecks \
  +Silmaril.Languages.Starlark.Lists.Thms +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_xor_dir="$starlark_unicode_check/set-xor"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetXorFixtures.lean "$set_xor_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-xor-oracle.go" "$set_xor_dir"
)
```

### Named set union assignment

Compare unchanged `name |= right` sources for load/RHS/store order, binding
replacement versus mutation, original aliases, self-union, frozen and
active operands, mixed-type faults, and unchanged integer and dictionary
branches. Uncapped Go results are labeled wider controls. Checked-only cases exercise malformed
cells, independent input and final caps, and a lexical owned-slot write.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIorChecks \
  +Silmaril.Languages.Starlark.Functions.NamedAugment.Thms
set_ior_dir="$starlark_unicode_check/set-ior"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIorFixtures.lean "$set_ior_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-ior-oracle.go" "$set_ior_dir"
)
```

### Direct list-indexed set union assignment

Run the same sources through checked Lean and pinned Go. The fixtures cover
one receiver/index evaluation, capture before RHS replacement, reached set
mutations, negative index renormalization after growth, invalid index after
shrinkage, active-list store failure, mixed and RHS faults, and self-union.
Wider controls cover Go's uncapped inputs/final size. The host controls distinguish Go's
observable effects and error priority from checked-only exact heap retention
on failure after allocation, malformed states, and capacity refusals.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIndexIorChecks \
  +Silmaril.Languages.Starlark.Functions.IndexedAugment.Thms
set_index_ior_dir="$starlark_unicode_check/set-index-ior"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIndexIorFixtures.lean "$set_index_ior_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-index-ior-oracle.go" "$set_index_ior_dir"
)
```

### Named set subtraction

Compare unchanged `name -= right` sources for load/RHS/store order,
fresh rebinding, ordered left survivors, aliases/self, frozen and active
inputs, mixed-type faults, and the four numeric operand combinations.
Uncapped Go snapshot sizes are wider controls. Lean host checks exercise malformed state, both
input caps, exact survivor words, and owned lexical-slot writeback.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIsubChecks \
  +Silmaril.Languages.Starlark.Functions.NamedAugment.Thms
set_isub_dir="$starlark_unicode_check/set-isub"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIsubFixtures.lean "$set_isub_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-isub-oracle.go" "$set_isub_dir"
)
```

### Named set intersection

Compare unchanged `name &= right` sources for load/RHS/store priority,
fresh rebinding, right-hand order and stored values, aliases/self,
frozen and active inputs, mixed-type faults, and unchanged integer AND.
Uncapped Go snapshot sizes are wider controls. Lean host checks cover malformed cells, both
input caps even with no hits, exact float words, and lexical slot writeback.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIandChecks \
  +Silmaril.Languages.Starlark.Functions.NamedAugment.Thms
set_iand_dir="$starlark_unicode_check/set-iand"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIandFixtures.lean "$set_iand_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-iand-oracle.go" "$set_iand_dir"
)
```

### Named set symmetric difference

Compare unchanged `name ^= right` sources for load/RHS/store priority,
fresh rebinding, cancellation of equal keys, ordered survivors, old aliases
and self-XOR, frozen and active inputs, mixed-type faults, and unchanged
integer XOR. Uncapped Go snapshots or final results are wider controls. Checked-only cases cover malformed
cells, separate input and final caps, survivor words, lexical slot writeback,
and refusal after RHS effects. A shared case reaches a transient Go clone
size of 1,025 but finishes at 1,024.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIxorChecks \
  +Silmaril.Languages.Starlark.Functions.NamedAugment.Thms
set_ixor_dir="$starlark_unicode_check/set-ixor"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIxorFixtures.lean "$set_ixor_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-ixor-oracle.go" "$set_ixor_dir"
)
```

### Direct list-indexed set difference, intersection and symmetric difference

Each operator is compared on unchanged sources covering receiver/index/RHS
effect order, replacement after capture, reached operand mutations, negative
index write-back after growth, read and store failure, aliases, and integer
controls. Host cases compare exact surviving float words and frozen/active
behavior. Separate wider controls cover uncapped Go snapshots and the
uncapped XOR result. Lean-only heap cases distinguish
plan refusal without allocation from retaining a fresh append on failed store.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetIndexSiblingsChecks \
  +Silmaril.Languages.Starlark.Functions.IndexedAugment.Thms
set_index_siblings_dir="$starlark_unicode_check/set-index-siblings"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetIndexSiblingsFixtures.lean "$set_index_siblings_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-index-siblings-oracle.go" "$set_index_siblings_dir"
)
```

### Direct dictionary-slot set augmentation

For each of `|=`, `-=`, `&=`, and `^=`, compare captured dictionary/key/old
value, replacement and removal on the RHS, original numeric key objects
and row order, signed-zero reinsertion, tuple aliases, self and integer
cases, and initial-key/RHS/store fault priority. Separate wider cases
cover uncapped Go operands or results.
Host checks compare exact set representative words and frozen or active
behavior. Checked-only controls cover exact retained allocation on store
failure, guard/key priority at the continuation, malformed operands,
both input caps, and final union/XOR caps.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetDictIndexChecks \
  +Silmaril.Languages.Starlark.Functions.IndexedAugment.Thms
set_dict_index_dir="$starlark_unicode_check/set-dict-index"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetDictIndexFixtures.lean "$set_dict_index_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-dict-index-oracle.go" "$set_dict_index_dir"
)
```

### Comprehension-staged indexed set augmentation

Compare all four operations after an effectful RHS comprehension, including
saved list/index/old value, restoration of a shadowed local, growth and
shrinkage, saved dictionary key with row removal, and faults before,
inside, or after the RHS. Integer and mixed-type controls exercise the
ordinary fallback. The same wider source reaches the last yield in both
runtimes; Go stores the result while the checked constructor cap refuses.
Checked-only state comparisons isolate retained allocation on a failed
store from a genuine partial-RHS error, which skips the continuation.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetStagedIndexChecks \
  +Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
set_staged_index_dir="$starlark_unicode_check/set-staged-index"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetStagedIndexFixtures.lean "$set_staged_index_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-staged-index-oracle.go" "$set_staged_index_dir"
)
```

### Ordered set text

The same UTF-8 sources run in Lean and pinned Go with the stock constructor
explicitly enabled. Successful exports are compared as whole output byte
strings: empty sets, original representatives after numeric duplicates,
growth order, nested aliases, stock calls, and percent and brace fields.
The controls cover default rejection, lexical shadowing, reached list effects,
scanner priority, depth/task/quoted-input limits, and 65,535/65,536/65,537-byte
boundaries. Go's success or later fault where it has no corresponding bound
is checked separately. The oracle does not exercise set mutation, language
iteration, or operators.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
set_text_dir="$starlark_unicode_check/set-text"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/SetTextFixtures.lean "$set_text_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/set-text-oracle.go" "$set_text_dir"
)
```

## String percent formatting

Export the same UTF-8 modules used by Lean. Pinned Go checks the exact
bytes and retained operand effects, including raw templates, keys and
values. CPython runs the common syntax unchanged and checks selected
differences in formatting and fault precedence.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentFormatChecks \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/percent-oracle.go" "$starlark_unicode_check"
)
python3 scripts/starlark/unicode/percent-cpython.py "$starlark_unicode_check"
```

### Percent character conversion

Pinned Go and CPython run the same sources unchanged. The common cases
cover integer and Unicode-string inputs, tuple and named routing, and a
four-byte scalar at the output cap. The distinguishing controls exercise
surrogates, Booleans, malformed Starlark strings, and a late character
fault after an oversized quoted field.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentCharacterChecks \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentCharacterFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/percent-character-oracle.go" "$starlark_unicode_check"
)
python3 scripts/starlark/unicode/percent-character-cpython.py "$starlark_unicode_check"
```

### Float operands in integer percent fields

The source fixtures cover decimal overlap, pinned Go's radix conversions,
nonfinite errors, and the size bound. The two bit-grid drivers compare
both signs and eight fractions at each of the 2,048 binary64 exponents.
Each record gives the unsigned bits followed by the exact signed integer
or the nonfinite classification.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentFloatIntChecks \
  +Silmaril.Languages.Starlark.Binary64.Truncation.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatIntFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/percent-float-int-oracle.go" "$starlark_unicode_check"
)
cmp "$starlark_unicode_check/lean-bits.txt" "$starlark_unicode_check/go-bits.txt"
python3 scripts/starlark/unicode/percent-float-int-cpython.py "$starlark_unicode_check"
```

### Fixed-precision float fields

The fixtures exercise the shared finite `%f` cases, the pinned Go
`%F` behavior, integer coercion, and failures and effects at the output
boundary. The bit-grid drivers compare both signs and eight fractions
for every binary64 exponent. Each record holds the unsigned bits and
the exact text from both fields.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentFloatDecimalChecks \
  +Silmaril.Languages.Starlark.Binary64.DecimalFormat.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatDecimalFixtures.lean "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/percent-float-decimal-oracle.go" "$starlark_unicode_check"
)
cmp "$starlark_unicode_check/lean-bits.txt" "$starlark_unicode_check/go-bits.txt"
python3 scripts/starlark/unicode/percent-float-decimal-cpython.py "$starlark_unicode_check"
```

### Scientific float fields

The Go driver runs unchanged source at the same pin and compares every
listed result byte (including the raw byte and exactly 65,536 bytes).
Lean tests faults and the reached store: bad types, missing and surplus
operands, missing keys, flags, first-field failure, and a late field
failure that beats output preflight. A 65,537-byte output is a
deliberate checked-profile rejection, not a Go error. Source covers
both signs of integer coercion around the binary64 overflow midpoint
and overflow of integers wider than 1024 bits.

The encoded-operand oracle compares both `%e` and `%E` via the checked
percent dispatcher and pinned Starlark-Go. It covers both sign bits and
eight fraction patterns at all 2,048 binary exponents, neighbors of
representations of decimal decades and carry boundaries, exact halfway
cases with both parities (and a carry on a tie), and 8,192 deterministic
full words. The records are deduplicated. CPython separately checks
shared finite defaults and the special, Boolean, overflow, and flag
differences. This is differential evidence, not a proof about Go or CPython.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentFloatScientificChecks \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatScientificFixtures.lean emit "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/percent-float-scientific-oracle.go" "$starlark_unicode_check"
)
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatScientificFixtures.lean verify "$starlark_unicode_check"
python3 scripts/starlark/unicode/percent-float-scientific-cpython.py "$starlark_unicode_check"
```

### Shortest decimal candidates

This oracle compares the **signed exact decimal values** of Go's `%g` and
`%G` text with Lean's normalized candidates, not with a Lean formatter.
Rows cover both signs and eight fractions at every binary exponent,
encodings around decimal powers, two equal-distance decimal cases, and
8,192 deterministic full words. Nonfinite rows require the correct Go
special text and no Lean decimal candidate. The word driver additionally
checks each returned pair through Lean's checked source-literal converter.

A second file uses 20 signed exact dyadic inputs to compare Lean's cell
and nearest-even conversion with pinned Go's `strconv.ParseFloat`,
including the signed zero/subnormal tie, the subnormal/normal boundary,
asymmetric spacing around one, and the maximum-finite overflow boundary.
Go-only spelling assertions exercise the bytes around `1e-4`, `1e+6`,
marker case, integral `.0`, signed zeros, and specials. Go source also
checks named lookup, integer rounding/overflow and the reached type fault.
The candidate comparison is independent of the public text check below.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Checks
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/percent-float-shortest-oracle.go" "$starlark_unicode_check"
)
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatShortestFixtures.lean "$starlark_unicode_check"
```

### General float fields

The public `percentQuery` comparison checks exact **bytes** for both `%g`
and `%G` on the same 44,746-word corpus. This includes both sides of
Go's notation thresholds, adjacent powers, the two decimal ties, boundary
binary64 encodings, and nonfinites. A separate comparison runs unchanged
source against both implementations: exact outputs, raw and named
interpolation, both signs around integer overflow, the reached left-to-right
effects, and exact faults. It checks `%+10.2G`, `%10G`, `%.2g`, `%*g`, and
named precision as unknown conversions at the reached modifier byte;
operand exhaustion and missing keys still precede that check. A 65,536-byte
result is accepted on both sides. A 65,537-byte result faults only in
checked Lean; a later faulty field still wins over the cap.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.PercentFloatGeneralChecks \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatGeneralFixtures.lean emit "$starlark_unicode_check"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/percent-float-shortest-oracle.go" \
    "$starlark_unicode_check" --checked-source
)
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/PercentFloatGeneralFixtures.lean verify "$starlark_unicode_check"
```

### Scalar float text

The same source exercises `str`, `repr`, `%s`, `%r`, `.format` (default,
`!s` and `!r`), `%g`, and `%G`. The oracle constructs decimal literals for
both signs of selected binary64 boundary encodings and checks the parsed
word in both implementations before comparing the actual exported bytes.
It covers adjacent binary and decimal powers, both notation thresholds,
shortest decimal ties, signed zeros, the subnormal/normal transition, and
finite extremes. Infinities and both signs of NaN are constructed by
arithmetic; no specific NaN payload is assumed. Go's print hook is checked
on the same values, but `print` is not admitted in the Lean profile.

The source controls also check raw bytes, named lookup, exact 65,536-byte
output, reached operand effects, late field faults before the cap, and the
checked-only rejection at 65,537 bytes. These are observations against the
pin, not a proof about Go's shortest-digit algorithm.

```bash
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.ScalarFloatTextChecks \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Thms \
  +Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Thms \
  +Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
scalar_dir="$starlark_unicode_check/scalar-float-text"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/ScalarFloatTextFixtures.lean emit "$scalar_dir"
(
  cd "$starlark_unicode_check/oracle"
  GOTOOLCHAIN=local go run "$starlark_repo/scripts/starlark/unicode/scalar-float-text-oracle.go" "$scalar_dir"
)
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/unicode/ScalarFloatTextFixtures.lean verify "$scalar_dir"
```
