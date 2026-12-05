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
failure that beats output preflight. A 65,537-byte output and `%g`/`%G`
are deliberate checked-profile rejections, not Go errors. Source covers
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
