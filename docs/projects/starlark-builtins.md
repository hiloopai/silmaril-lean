# Starlark universal built-in calls

This profile follows the Bazel-team specification at
`c0af0ea03dc90d3bbc021394b693e6957cc15030`. The raw `spec.md` SHA-256 is
`9e1e2b52717512968270bc99ca79aa8c9014df99a9befd0b47eed59c7c848597`.
[Built-in functions][builtins] · [Name resolution][names]

## API and observations

`Lists.Builtin.resolve` maps supported universal names to typed IDs after
lexical lookup has ruled out a shadowing binding. A resolved `Lists.Code.builtin`
expression denotes the first-class value for that ID. It can be stored,
captured, passed as an argument, called through a local binding, or used as a
dictionary key. Its key encodes the universal ID and its truth value is true.
It has no heap allocation or reachable cells of its own. The scalar resolver
and the existing resolved collection constructors retain their entry points.
[Shared value and syntax definitions](../../Silmaril/Languages/Starlark/Lists/Defs.lean)

The existing call evaluates the callee and operands left to right, expands
`*` and `**`, and dispatches on the resulting callable value. For these
built-ins, a nonempty expanded keyword list fails before arity or operand
type checks. For example, an empty `**{}` expands to no keywords. Errors
carry the built-in ID and the offending keyword, arity bounds or value.
Earlier operand effects persist on failure, and the call destination is
written only on success. Built-in dispatch uses no lexical activation or
declaration-stack entry.
[Call definitions](../../Silmaril/Languages/Starlark/Functions/Defs.lean)

| Built-in | Positional arguments | Values and store |
| --- | --- | --- |
| `bool` | Zero or one | Existing truth rules for all supported values. The zero-argument result is `False`. |
| `len` | Exactly one | List, tuple or range length, dictionary entry count, or string and element-view byte length. Other represented types give a type error. |
| `type` | Exactly one | A string naming the existing value tag, including `NoneType`, `function` and `builtin_function_or_method`. |
| `repr` | Exactly one | Bounded quoted text for UTF-8 or raw Starlark strings and exact spellings for the admitted scalars. |
| `str` | Exactly one | Passes existing Starlark strings through and shares the admitted scalar spellings with `repr`. |
| `list` | Zero or one | Allocates a fresh mutable list. The optional iterable is a list, tuple, dictionary, range or string element view. |
| `tuple` | Zero or one | Returns an immutable tuple over the same iterable domain. The internal tuple cell carries its structural key when hashable. |
| `range` | One to three | Checks integer parameters in order, rejects a zero step, and returns an immutable range without allocating a heap cell. |
| `abs` | Exactly one | Returns exact integer magnitude or clears the sign of a binary64 input. Booleans and other nonnumeric arguments give a type error. |
| `any` | Exactly one | Returns `True` at the first truthy item of a list, tuple, dictionary, range or string element view. Exhaustion gives `False`. |
| `all` | Exactly one | Returns `False` at the first falsy item of the same iterable types. Exhaustion gives `True`. |

Dictionary iteration yields keys in insertion order. Both constructors make
shallow snapshots, retaining the identities of referenced elements.
Copying a frozen list can produce a mutable outer list with frozen elements
still shared. The built-ins only read input cells. They run no Starlark code
while copying, and leave the active-iterator stack alone. The three
inspection built-ins and `range` leave the heap alone after operand evaluation.
[Built-in definitions](../../Silmaril/Languages/Starlark/Functions/Builtins/Defs.lean)

## Stock repr and str

The universal bindings use the same lexical resolution and first-class
callable path as `len` and `type`. Direct calls, aliases and captured
defaults resolve through that path. A local parameter or module definition
can shadow the universal spelling. Both calls take exactly one expanded
positional argument. Reached argument evaluation and spread errors come
first, then unexpected keywords, then positional arity, then rendering
and its output-size check. Pinned Go uses different diagnostic wording
for the two builtins. The checked faults retain the builtin ID and the
reached keyword or arity. Dispatch adds no language heap cell and
preserves the full state reached during argument preparation.
[Pinned repr spec][spec-repr] · [Pinned str spec][spec-str] · [Pinned Go repr][go-repr] · [Pinned Go str][go-str] · [Pinned positional checks][go-positional-unpack]

Both builtins share the decimal integer, Boolean, and `None` spellings
with `format`. For Starlark strings, `repr` uses the same
[checked quoting](#bound-string-format) as `!r`. It returns ordinary
UTF-8 text, including for raw inputs. It escapes malformed bytes and
preserves the valid encoding of U+FFFD where printable. The quoting
pass checks the exact byte length before assembly. Scalar spelling is
measured before returning a new result. The checked cap is 65,536
bytes for either new result, whereas pinned Go also returns larger
results. `str` returns its existing string value with the original
bytes and carrier. No new string is constructed and there is no size
check on that identity path. A separate host control checks this on a
65,537-byte raw string. The Starlark `bytes` type and its `str`
transcoding rule remain outside the admitted domain.
[Renderer and state theorems](../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Thms.lean) · [UTF-8 quote theorem](../../Silmaril/Languages/Starlark/Functions/Builtins/StringQuote/Thms.lean)

Floats, collections including cycles, ranges, views and callables raise
a typed operand fault in the checked profile. Pinned Go additionally
renders these inputs. The same-source oracle checks Go's cyclic-list
and float results alongside the reached operand effects.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringRenderChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#stock-repr-and-str)

## String percent formatting

The written interpolation grammar uses a single conversion byte after
`%` and treats adjacent `%%` as a literal percent without consuming
an operand. A tuple on the right supplies its immediate fields in order.
Every other value supplies one positional argument. To use a tuple as a
single conversion argument, the source must wrap it in a singleton tuple.
The inner tuple then reaches the rendering rule, where aggregate values
remain outside the checked profile.
[Pinned interpolation spec][spec-percent] · [Pinned Go parser][go-percent]

Ordinary `%` with a text or raw Starlark string on the left uses the
same checked rendering pieces as `format`. `%s` copies string bytes
and uses the common integer, Boolean and `None` spellings. `%r`
quotes Starlark strings, including malformed bytes. The integer forms
`%d`, `%i`, `%o`, `%x`, and `%X` use exact signed integer
spellings without prefixes. They accept integers and truncate finite
binary64 values toward zero. Booleans fault in those forms. The `%f`, `%F`,
`%e`, and `%E` fields follow the pinned Go behavior described below.
Aggregate rendering and the remaining float forms stay outside this slice.
Flags, width, precision and length modifiers are outside the grammar.
Numeric modulo and the existing augmentation rules retain their dispatch.

Pinned Go adds `%(key)` to the written positional grammar. The checked
route reads a live canonical dictionary by the exact Starlark string
bytes in the field name. Names end at the first closing parenthesis.
Key parsing and lookup precede conversion validation. A reached named
conversion advances the positional index and may itself be `%`.
A dictionary operand bypasses the final surplus-argument check. For
positional fields, exhaustion precedes validation of the conversion,
including a trailing `%`. Without a dictionary, leftover arguments
fault after the scan. Host mappings are outside the checked value model.

Both operand expressions run left to right before the parser reads any
operand fields. It stops at the first reached failure. After the scan and
surplus check, the exact 65,536-byte size limit is tested before output
assembly. The result uses ordinary UTF-8 text or a raw Starlark string
according to the assembled bytes. Neither exit adds a language heap cell.
The independent rules agree with the executable on the exact result or
fault and preserve the full reached state.
[Interpolation rules and proof](../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean) · [Operator agreement](../../Silmaril/Languages/Starlark/Lists/Thms.lean)

The same-source CPython controls distinguish padding and sign flags,
Boolean numeric formatting, single-quote repr, named `%`, and the
precedence of incomplete format text on an exhausted operand. Pinned
Go and CPython can return the 65,540-byte result that reaches the checked
cap. Raw-fragment source controls compare byte output with pinned Go.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFormatChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#string-percent-formatting)

### Fixed-precision float fields

The checked `%f` gives the ordinary fixed decimal spelling with six
fractional digits. It decodes the represented binary64 into exact dyadic
units, scales the magnitude by one million, and uses arbitrary-precision
quotient and remainder. The independent rules choose the nearer scaled
integer and the even integer at an exact tie. The bits retain the sign on
zero and on negative magnitudes that round to zero. The fixed spelling
pads the fractional component with zeros. For both `%f` and `%F`, pinned
Starlark-Go spells the specials `+inf`, `-inf`, and `nan`, ignoring the
NaN sign and its payload. The written spec says `%F` is equivalent to
`%f`. Pinned Go forwards finite `%F` to `strconv.FormatFloat`, which
returns the literal text `%F`. The checked field follows this Go result.
[Interpolation spec][spec-percent] · [Pinned Starlark-Go renderer][go-float-display] · [Go decimal dispatch][go-decimal-dispatch] · [Go decimal tie rule][go-decimal-tie]

Both fields accept direct binary64 values and integers. Integer operands
round once to binary64, with nearest-even rounding and signed infinity at
overflow. This uses the existing exact integer coercion and its overflow
midpoint, with the `AsFloat` result policy used by pinned Go for these
fields. The ordinary arithmetic path retains its finite-only coercion.
Argument evaluation and field selection precede the type check. Invalid
operands, including Booleans, raise the reached conversion's type fault.
A later reached error can precede the shared 65,536-byte preflight.
Rendering preserves the reached store and uses the same raw-byte result
construction as the other percent fields.
[Pinned Go parser][go-percent] · [Pinned integer conversion][go-int-float] · [Exact rounding and text rules](../../Silmaril/Languages/Starlark/Binary64/DecimalFormat/Thms.lean) · [Integer coercion](../../Silmaril/Languages/Starlark/Binary64/Arithmetic/Thms.lean) · [Interpolation agreement](../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

Same-source Go and CPython controls cover ties, signed zeros, subnormals,
carry, powers of ten, the largest finite value, integer overflow, and
reached effects. CPython formats `%F` numerically, uses uppercase special
spellings for it, omits the positive-infinity sign for `%f`, accepts
Booleans and raises on integer coercion overflow. A separate binary64
grid compares both fields against Go across all exponents, both signs,
and eight representative fractions.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatDecimalChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#fixed-precision-float-fields)

#### Scientific float fields

Checked `%e` and `%E` start from the exact represented binary64 value, not
from the source token or a shortest decimal. For a nonzero magnitude `x`,
the independent rules locate the unique decade `k` with `10^k ≤ x < 10^(k+1)`
by inequalities on integers after clearing denominators. They round
`(x / 10^k) × 10^6` to the nearest integer (even at a tie). A coefficient
of `10^7` becomes `10^6` and increments `k`; every other nonzero result
already has seven digits. Zero prints `0.000000` at exponent `+00`, with
its original sign bit. The suffix has the conversion's `e`/`E`, an
explicit sign, and at least two decimal digits. The Lean theorem proves
agreement for every input word, including signed zeros, infinities and
NaNs. The percent proof then connects those rules to field dispatch and
the same first-fault scan, reached state, and 65,536-byte cap.
[Scientific rules and agreement](../../Silmaril/Languages/Starlark/Binary64/ScientificFormat/Thms.lean)

The [written spec][spec-percent] specifies exponential format and case,
but leaves the detailed `%e` rules unspecified. Pinned Starlark-Go uses
`AsFloat`: float operands keep their represented value, integers round
once to binary64 (including signed overflow to infinity), and Booleans
fault. Go passes finite operands to `strconv.FormatFloat` with precision
six; it intercepts nonfinite operands first and prints `+inf`, `-inf`,
and `nan` in both cases. CPython agrees on the sampled finite default
spellings but omits the positive-infinity sign, prints uppercase specials
for `%E`, accepts Booleans and flags/width/precision, and raises
`OverflowError` for integers that overflow binary64.
[Pinned Go parser][go-percent] · [Go integer conversion][go-int-float] · [Go exponent spelling][go-decimal-exponent] · [Source and oracle controls](../../scripts/starlark/unicode/README.md#scientific-float-fields)

#### Remaining float spelling sites

`%g` and `%G` request the shortest round-tripping significand in pinned Go.
Go's shortest-mode threshold for scientific notation is a decimal
exponent below −4 or at least 6. Otherwise it uses fixed notation.
Starlark appends `.0` when the shortest result has neither a point nor
an exponent. The marker is uppercase for `%G`, and the special spellings
remain lowercase for all six conversions.
[Pinned Starlark-Go renderer][go-float-display] · [Go shortest and notation code][go-decimal-dispatch] · [Go exponent spelling][go-decimal-exponent]

Stock `str(float)` and `repr(float)` use the lowercase shortest path
in pinned Go. The same spelling applies to percent `%s` and `%r`, and to
default, `!s`, or `!r` format fields for float operands. Stock calls check
expanded arguments, keywords and arity before rendering. A reached format
field resolves its operand before validating its spec and conversion.
Nonempty format specs remain unsupported by pinned Go. The checked
profile still excludes these float operands at those sites and does not
implement `%g` or `%G`. Shortest-roundtrip selection and recursive
aggregate rendering remain separate proof obligations.
[Stock calls](#stock-repr-and-str) · [Format field order](#bound-string-format) · [Pinned Go repr][go-repr] · [Pinned Go str][go-str] · [Pinned Go format][go-string-format]

### Float operands in integer percent fields

The written spec allows floats to truncate to integers for integer
conversions. Pinned Go routes all five integer fields through
`NumberToInt`, including Go's additional decimal alias `%i`. Its
signed-64-bit fast path truncates toward zero. Its large-value path
divides an exact rational using arbitrary-precision integers. Binary64
values outside the fast path already have integral magnitude because of
their exponent, so the large-value path gives the same truncation.
[Pinned interpolation spec][spec-percent] · [Pinned Go parser][go-percent] · [Pinned Go coercion][go-percent-number-to-int]

The checked implementation decodes the stored bits into exact units
of `2^-1074`. It divides the absolute unit count by `2^1074`
with arbitrary-precision arithmetic and then restores the sign. Signed
zeros, subnormals, and all magnitudes below one give integer zero.
The independent interval rule characterizes the signed truncation for all
finite encodings and distinguishes NaN from either infinity. Those faults
keep the reached conversion byte in the diagnostic. Argument selection
comes first, and a nonfinite fault precedes later fields and the unchanged
size preflight. The shared sizing and assembly use the resulting integer's
spelling in the selected radix.
[Truncation rules and proofs](../../Silmaril/Languages/Starlark/Binary64/Truncation/Thms.lean) · [Interpolation agreement](../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

Same-source controls cover signed fractions, subnormals, the signed-64-bit
boundary, the greatest finite binary64 value, named fields, and late
faults before the cap. CPython agrees on finite decimal truncation and
rejects floating operands in the octal and hex fields. A separate
32,768-encoding grid compares each exponent, both signs, and eight
fractions with pinned Go's actual coercion.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatIntChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#float-operands-in-integer-percent-fields)

### Percent character conversion

The written interpolation table omits `%c`. Pinned Go admits it through
both positional and named fields. Its integer operand must be in
`0..0x10FFFF`, inclusive. Negative numbers and integers above that bound
report the code point fault, including integers outside signed 32 bits.
Go's rune writer emits U+FFFD for a surrogate integer in that interval.
Other code points emit their exact UTF-8 encoding, including NUL and
noncharacters. The written spec separately rejects surrogates in Unicode
*literal escapes*. That rule does not describe Go's `%c` conversion.
[Pinned interpolation spec][spec-percent] · [Pinned literal spec][spec-percent-escapes] · [Pinned Go parser][go-percent]

A Starlark string must be consumed by one UTF-8 decoding unit. A valid
scalar, including an encoded U+FFFD, is emitted in full. A malformed
single byte emits U+FFFD. The empty string, two scalars, or any trailing
bytes after the first decoding unit raise the single-character string
fault. Booleans, floats and other operand types raise the character
type fault. CPython accepts Booleans as integers and preserves
surrogate code points in its Unicode strings. Raw Starlark controls
use `elems` to expose the byte-oriented cases.
[Same-source character controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentCharacterChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#percent-character-conversion)

The independent character rules distinguish encoded scalar prefixes
from malformed input. Agreement proves the exact result or fault and
bounds each successful piece to at most four bytes. Selection and
dictionary lookup run before conversion, and a reached character
fault takes precedence over subsequent fields and the total size
check. The shared renderer keeps the 65,536-byte preflight and preserves
the full reached state on either exit.
[Character and interpolation proofs](../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

The remaining float spellings and aggregate rendering are tracked with
the [fixed-precision fields](#fixed-precision-float-fields).

## Materializing ranges

`list(range(...))` and `tuple(range(...))` consume the same exact cursor as
a function-body loop, in yield order. The cursor is collected only after
the operand and the call's expansion, keyword and arity checks succeed.
The constructor then adds one result cell using the existing list or tuple
allocation rule, including for an empty range. A rejected call retains
earlier operand effects and adds no result cell. The range is immutable,
and reading it changes neither the heap nor active iterator guards.
[Pinned list spec][list] · [Pinned tuple spec][tuple] · [Pinned Go list][go-list] · [Pinned Go tuple][go-tuple]

Materializing a range takes time and storage proportional to its length
in elements, with exact integer arithmetic for cursor steps. The denotation
terminates by the remaining count. There is no language-level size cutoff
or fuel error. Executing large materializations depends on host memory.
The Go implementations preallocate for their host-width range length.
The common-profile fixture uses small ranges, and the Lean fixture includes
a short range with exact endpoints outside Go's host integer width.
[Cursor definition](../../Silmaril/Languages/Starlark/Lists/Iteration/Defs.lean) · [Lean fixtures](../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Pinned Go fixtures](../../examples/starlark/builtins/check.go)

## Integer magnitude and iterable truth

`abs` uses arbitrary-precision integer magnitude. `any` and `all` acquire
the existing snapshot or range cursor after argument expansion, keyword and
arity checks. They truth-test one yielded value at a time, using dictionary
keys in insertion order. String element views yield one truthy string per
byte, including invalid standalone UTF-8 bytes. A decisive item ends the scan without advancing
again. The quantifiers read ranges lazily, with work proportional to the
number of cursor steps reached. String values can be truth-tested as items.
Plain strings are invalid iterator operands in the spec, Go and this profile.
[Pinned spec for abs][abs] · [Pinned spec for any and all][any] · [Pinned iteration rules][iteration] · [Pinned Go implementation][go-pure]

The builtin phase preserves the entire reached state. For represented
iterables the cursor and truth reads execute no user code, so they use the
incoming iterator stack throughout. Go acquires an iterator and calls
`Done` on both exhaustion and an early decision. The Go fixture observes
this through a host iterator and host `Truth` callbacks, which are outside
the Lean profile. On arbitrary resolved stores, a malformed receiver can
fail during acquisition, and a malformed collection item can fail when its
truth is read. The first reached read error keeps its category. The fixtures
check that a decisive item can leave a malformed tail unread.
[Operational scan rules](../../Silmaril/Languages/Starlark/Functions/Builtins/Operational/Defs.lean) · [Exact cursor and state theorems](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Lean fixtures](../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Go fixtures](../../scripts/starlark/builtins/check.go)

The pinned spec and Go agree on the results for the common input domain.
Go's positional unpacker rejects expanded keywords before arity and type.
The spec describes the results in terms of collection elements, while Go
accepts any value implementing `Iterable`, including element views and host
types. The checked quantifiers use the shared iterator domain, which excludes
sets, bytes and host values. Ranges use exact integers and
counts in Lean, and Go's range constructor uses host-width integers.
The fixtures compare range results within that shared domain and exercise
a larger lazy range only in Lean.
[Pinned spec for abs][abs] · [Pinned spec for any and all][any] · [Pinned Go argument checks][go-unpack] · [Pinned Go range][go-range]

## Resolved binary64 values

A resolved client can supply `Starlark.Value.float bits` through the scalar
value branch of the existing store. The `UInt64` is the binary64 interchange
encoding. Lean's structural equality distinguishes all different bit
patterns, including the two zero signs and distinct NaN payloads. This
low-dependency carrier preserves the same bits as Silmaril's IEEE `F64`.
[Value definitions](../../Silmaril/Languages/Starlark/Defs.lean) · [IEEE model](../../Silmaril/Numeric/Ieee754.lean)

`abs` clears the sign bit and preserves the exponent and fraction, including
a NaN's payload and quiet bit. Both zeros become positive zero, negative
infinity becomes positive infinity, and the largest finite magnitude stays
finite. This operation needs no rounding, overflow handling, or host
floating-point environment. The specification does not pin a NaN payload
policy for `abs`. The raw-bit rule follows pinned Go's `math.Abs`.
Both signed zeros are false, and every other encoding is true. The same
truth test applies in `bool`, `any`, `all` and existing conditionals.
`type` returns `"float"`. The operator rules characterize magnitude by
remainder modulo `2^63` and give exact truth results.
[Pinned floats][spec-floats] · [Pinned abs][abs] · [Go abs][go-abs] · [Operator theorems](../../Silmaril/Languages/Starlark/Binary64/Thms.lean)

## Scalar numeric comparison

The scalar evaluator uses language comparison for `==`, `!=`, `<`, `<=`,
`>` and `>=`. The two signed zeros compare equal. Every NaN compares equal
to every other NaN and greater than positive infinity. Negative infinity
is below every finite value. Booleans order as `False < True` and compare
unequal to numbers. Ordered Boolean–number comparisons give `binaryType`.
Structural Lean equality still distinguishes encodings for observations of
state and returned values.
[Pinned floating-point numbers][spec-floats] · [Pinned comparisons][spec-comparisons] · [Pinned Booleans][spec-booleans] · [Go scalar comparisons][go-compare]

Finite operands are compared in integer units of `2⁻¹⁰⁷⁴`, the least positive
binary64 value. A subnormal contributes its signed fraction. A normal with
encoded exponent `e` contributes its signed significand times `2^(e-1)`.
An integer contributes its exact value times `2^1074`. This gives exact
mixed comparison even above `2^53`. The operational field rules reconstruct
the original sign, exponent and fraction. Separate comparison rules derive
an order and interpret the operator. `decodes_iff_decode` and
`orders_iff_compareNumbers` give agreement on the intermediate observations.
`compares_iff_applyBinary` and `eval_iff_denoteExpr` give agreement on the
result or error, including left-to-right operand evaluation.
[Binary64 theorems](../../Silmaril/Languages/Starlark/Binary64/Thms.lean) · [Scalar theorems](../../Silmaril/Languages/Starlark/Thms.lean) · [Pinned Go controls](../../scripts/starlark/binary64/check.go)

## Numeric dictionary keys

An integer or binary64 key encodes the exact comparison observation. Finite
codes use signed `2⁻¹⁰⁷⁴` units, each infinity has its own tag, and NaN codes
share one tag. Booleans have a separate code from every number.
`scalar_key_eq_iff_eq` proves equality of scalar key encodings exactly when
language `==` returns `True`. `scalar_key_match_iff_eq` gives the same result
for the Boolean test that dictionary lookup and replacement use.
[Pinned dictionaries][spec-dicts] · [Pinned hashing][spec-hashing] · [Key theorems](../../Silmaril/Languages/Starlark/Lists/Thms.lean)

Updating through an equivalent key keeps the original displayed key and
its iteration position. The fixtures check the original signed-zero and
NaN bits, and lookup through both an integral float and its equal integer.
Tuple allocation composes the field codes in its cached encoding. Nested
tuples therefore match when their corresponding numeric fields compare
equal, and an unhashable list field still makes its enclosing tuple
unhashable. [Resolved list and tuple comparison](starlark-lists.md#list-and-tuple-equality-and-membership)
traverses actual fields under a separate depth policy. [Dictionary equality](starlark-lists.md#dictionary-equality)
uses the key cache for correspondence and the bounded comparator for values.
[Pinned Go replacement][go-key-insert] · [Lean fixtures](../../Silmaril/Languages/Starlark/Binary64/Checks.lean) · [Go controls](../../scripts/starlark/binary64/check.go)

Go uses hash buckets followed by numeric equality, so `1` and `1.5` can
share a hash and still occupy separate entries. The Lean store tests
canonical codes in its entry list and gives no language `hash` operation.
Both reject an equivalent second key in a dictionary display, as the
spec requires. Go writes the second value into its private dictionary
before raising the duplicate error. The Lean evaluator retains the first
value in the accepted prefix of the reached heap. With Go's default
comparison depth limit of 10, a lookup through ten nested singleton tuples
can fail before comparing their numeric leaves. Lean compares the flattened
cache without a recursive comparison depth limit.
[Pinned display rules][spec-dict-display] · [Pinned Go display][go-key-display] · [Go float hashing][go-float-values] · [Go comparison limit][go-key-depth]

The UTF-8 expression path supports decimal literals, implicit integer
conversion for numeric operators, and binary64 arithmetic. The separate
`float()` builtin remains outside this profile. The Go controls below include
its explicit conversion and special string spellings.
[Expression profile](starlark-frontend.md#integer-and-binary64-arithmetic-expressions) · [Go conversion][go-float] · [Pinned float conversion][spec-float-conversion] · [Go controls](../../scripts/starlark/binary64/check.go)

## Agreement

`Builtins.invoke` is total over expanded arguments and the current state.
`invokes_iff_invoke` proves its exact result, error and store agree with the
independent built-in rules. Range materialization uses `CursorCollects`,
whose yield order agrees with collection by `cursorCollects_iff_collect`.
`truthScans_iff_truthCursor` gives both directions for cursor exhaustion,
continuation, a decisive item or the first truth-read failure.
`exec_iff_denoteBody` composes builtin dispatch with ordered callee evaluation,
operand evaluation and expansion in resolved calls, including checked
expression operands. `lower_preserves` preserves the exact heap and visible
bindings under scratch projection.
[Operational rules](../../Silmaril/Languages/Starlark/Functions/Builtins/Operational/Defs.lean) · [Built-in theorem](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Cursor theorem](../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean) · [Lowering theorem](../../Silmaril/Languages/Starlark/Functions/Lowering/Thms.lean)

## Bound list append

A bound `list.append` is a true `builtin_function_or_method` that carries
the receiver's heap address. It accepts one positional value of any admitted
type. The dispatcher uses the existing builtin argument and expansion rules.
The shared `appendAt` primitive appends the value by reference and returns
`None`. The independent `Appends` rules distinguish a missing or wrong-kind
cell, a frozen list, an active iterator, and the exact single-cell update.
[UTF-8 entry point](starlark-frontend.md#bound-list-append) · [Operational rules](../../Silmaril/Languages/Starlark/Lists/Operational/Defs.lean)

Pinned Go likewise binds a receiver, freezes it through the bound method,
and checks argument shape before mutation. CPython shares the saved-callee,
argument-order and live-receiver behavior, and permits append during list
iteration. The same-source controls compare output, reached effects and
error categories where the profiles overlap.
[Pinned Go callable](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L830-L877) · [Pinned append](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1333-L1345)

Method discovery, attribute stores, and host attributes are outside the
profile. Internal equality of receiver addresses carries no language-level
method identity. This slice rejects reached method comparisons, including
inside aggregate comparisons, and excludes methods from dictionary keys,
including tuples containing them. The spec admits built-in callable keys.
Pinned Go allocates a fresh identity on each lookup and both methods can
be keys. CPython compares repeated list-method lookups on the same receiver
equal. Separate oracle controls record those observations.
[Pinned spec on hashing](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#hashing) · [Pinned Go equality](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1547-L1571)

## Bound list extend and clear

`extend` takes one positional argument. The admitted iterable carriers are
lists, tuples, dictionaries in key insertion order, ranges and string
element views. Plain strings are rejected, as in the pinned Starlark profile.
`clear` takes zero arguments. Both return `None`, update the original
receiver and use its live guard. No new materialization bound is introduced.
Extension and list `+=` share the existing finite cursor collection path,
which materializes the snapshot in memory. Host and user-defined iterators
and sets are outside the extension iterable domain.
[Pinned list extend][spec-list-extend] · [Pinned list clear][spec-list-clear] · [Pinned Go implementation][go-list-edit]

The reached argument effects precede keyword and arity validation. For
`extend`, the iterable type check precedes the receiver guard, then frozen
rejection precedes active-iterator rejection. Actual source reads follow
the successful guard. The executable snapshot is shallow, including on
self-extension, and changes no iterator guards. Pinned Go uses a direct
append for list sources and iterates the others. The admitted snapshots
have no callbacks or intermediate observation. `extendList_self` states
the exact store update for aliasing receiver and source.
`listEdits_iff_editList`, `extendsFields_iff_extension` and
`extends_iff_extendAt` connect independent guard, cursor and edit rules to
the exact call outcome. The zero-argument clear rule uses the same guarded
edit with an empty replacement.
[Go extension loop][go-list-extend] · [Edit and iterator theorems](../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean)

CPython permits these mutations during list iteration and treats plain
strings as iterable. The common controls compare results, error categories,
effects and list contents. Bound list methods retain the existing exclusion of language identity
and dictionary keys. Dictionary receivers use the separate clear rule
below.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/BoundMethodChecks.lean)

## Bound list pop

List `pop` accepts zero or one positional argument. Checked call preparation
evaluates and expands the reached operands. Keyword rejection precedes
positional arity. An omitted index selects the last reached element. An
explicit index must be a Starlark integer in the signed 64-bit range of
the pinned Linux/amd64 Go oracle. Booleans and floats fail type checking.
Negative indices add the reached length. The resulting position must be
within the list. An empty default pop fails with an index of `-1`.
These method rules leave ordinary checked subscript index bounds unchanged.

The method checks the reached list and index before frozen and active-iterator
guards. A successful pop edits the original cell and retains the order of
the surviving fields. It returns the removed value by reference, including
when that value is the receiver itself, and allocates no result cell. An
error preserves the full store reached by operand evaluation.
`listPops_iff_popListAt` gives exact agreement with the independent rules.
[Proofs](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/ListPopChecks.lean)

The pinned spec's method entry rejects negative indices. Pinned Go and
the checked profile accept in-range negative indices, as does CPython.
CPython also accepts Boolean indices and permits the tested removal during
iteration before an immediate break. The signed-width conversion is
specific to the selected Go platform profile. Discovery, host receivers, attribute stores, and bound-method
identity and keys remain outside the slice.
[Pinned spec][spec-list-pop] · [Pinned Go pop][go-list-pop] · [Pinned Go integer conversion][go-list-pop-int]

## Bound list insert

`insert(index, value)` takes exactly two positional arguments. Checked
call preparation evaluates the receiver and both operands before method
dispatch. Keyword rejection precedes positional arity. The index then uses
the same signed 64-bit conversion as `pop` for the pinned Linux/amd64
Go profile. Non-integers, including Booleans, and integers outside that
range fail before any mutation guard.

The guarded edit checks frozen status first and active iterators second.
When the edit is reached, a negative index adds the live length. The
effective index is clipped to `[0, length]`, so either extreme can insert
at an endpoint. This also works for an empty list. The original list cell
gets the new sequence in order. The inserted value and every existing
element retain their references. The method returns `None` and adds no
heap cells of its own. The independent rules agree on each result or
error and the full reached state, including operand allocations on failure.
[Proofs](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/ListInsertChecks.lean)

The pinned spec and Go describe the same negative offset and endpoint
clipping. The checked conversion follows the oracle's native `int` width.
CPython matches the tested clipping and width errors on this platform.
It also accepts Boolean indices and permits the tested insertion during
iteration before an immediate break. Discovery,
host receivers, attribute stores, and bound-method identity and keys
remain outside this slice.
[Pinned spec][spec-list-insert] · [Pinned Go insert][go-list-insert] · [Pinned Go integer conversion][go-list-pop-int]

## Bound list remove and index

Both methods compare each reached list element as the left operand to the
sought value, with a fresh checked equality budget of 10 per comparison.
Only a mismatch advances. The first match or first comparison error ends
the search. The independent traversal rules record the position in the
original list. Nested numeric, sequence and dictionary comparisons keep
the existing comparator's domain and canonical lookup policy. A reached
unsupported comparison fails. For example, equal ranges match in pinned
Go and CPython and raise a comparison-type error in this profile.
[Search and method agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`remove(value)` requires one positional argument. The guarded live edit
checks frozen status and then active iteration before any search.
A match removes one element and returns `None`. Survivors keep their
order and original references. A miss or comparator error leaves the
reached store intact. The method adds no heap cells.

`index(value[, start[, end]])` reads the live list, including frozen or
actively iterated lists. It validates `start` and then `end` before
comparison. Omitted and explicit `None` bounds use the corresponding
endpoint. Explicit integers use pinned Go's signed 32-bit bound conversion.
Negative values add the reached length. Both bounds clip to `[0, length]`.
The search excludes the end, and reversed windows are empty. It returns
the first absolute index or reports a missing value. It preserves the
entire reached state on either exit.

The pinned spec describes the first match, mutation guards, and optional
bounds. Go supplies the numeric width and the reached comparison policy.
CPython accepts wider bounds on the tested platform, rejects explicit
`None` bounds, and treats Booleans as integers in bound conversion and
equality. It also uses identity in list searches, where pinned Go and the
checked comparator can reach the depth error on a cyclic value compared to
itself. CPython permits the tested removal during an iteration that
immediately breaks. These comparisons concern source observations.
Discovery, host receivers, attribute stores, and bound-method identity
and keys remain outside the slice.
[Pinned spec on remove][spec-list-remove] · [Pinned spec on index][spec-list-index] · [Pinned Go remove][go-list-remove] · [Pinned Go index][go-list-index] · [Go bounds][go-list-index-bounds] · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/ListSearchChecks.lean)

The seven list methods in the pinned spec and Go registry all have checked
stock receiver paths. Their individual profile bounds still apply.
[Pinned Go list method registry][go-stock-list-methods]

## Bound string startswith and endswith

Both methods take one to three positional arguments. A saved method retains
its original immutable string through rebinding. Call preparation evaluates
and expands the reached operands before dispatch. Keywords fail before
positional arity. The method checks the start bound and then the end bound
before reading or testing the pattern. Missing and explicit `None` bounds
use the endpoints. Explicit indices must be Starlark integers in the
signed 32-bit range. Negative indices add the UTF-8 byte length, then the
method clips both endpoints to `[0, length]`.

The selected byte window is half-open. A reversed window is empty. The
predicate can inspect a window that cuts through a code point. It creates
no intermediate language string. Ordinary checked slicing requires valid
UTF-8 when it produces a string. A string pattern is tested directly. Tuple
alternatives are tested left to right, stopping at the first match or
reached non-string field. Empty tuples and exhausted alternatives give
`False`. Nested tuple fields and other pattern carriers raise type errors
when reached. The rules specify prefix or suffix on the bytes and prove
agreement on the Boolean or error and the full reached state. The methods
add no heap cells, and dispatch errors retain operand effects.
[Independent rules and agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

The pinned spec describes the optional slice and tuple alternatives. It
allows 8-bit or 16-bit string elements. This profile follows pinned Go's
UTF-8 bytes, signed-width conversion, and reached tuple checks. CPython
indexes by Unicode code point, accepts Boolean and wider integer bounds,
and returns `False` for the tested empty affix when the start exceeds the
length or the window is reversed. The same-source controls distinguish
those cases. Attribute stores, discovery, host receivers, and bound-method
identity and keys remain outside this slice.
[Pinned spec on startswith][spec-string-startswith] · [Pinned spec on endswith][spec-string-endswith] · [Pinned Go predicate][go-string-affix] · [Pinned Go bounds][go-list-index-bounds] · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringAffixChecks.lean)

## Bound string find, rfind, index and rindex

Ordinary calls accept a string needle and up to two positional bounds.
Saved methods retain the original immutable string across rebinding.
Call preparation evaluates and expands operands in order. Dispatch rejects
keywords before checking arity and checks the needle type before validating
start and end in that order. Tuple alternatives belong to the affix methods.
Omitted or explicit `None` bounds select the endpoints. The shared checked
window rule converts signed 32-bit Starlark integers, adds the byte length
to negative bounds, and clips the results.

An occurrence fits entirely within the half-open UTF-8 byte window.
`find` and `index` select the first occurrence, and `rfind` and `rindex`
select the last, including overlapping occurrences. Results are absolute
byte offsets. A miss yields `-1` from `find` and `rfind` and a
substring-not-found error from `index` and `rindex`. An empty needle
matches at every boundary, including the end. When the window is reversed
it is empty, so either direction returns the clipped start for an empty
needle. A window can cut a UTF-8 code point. The methods allocate no language
values on the heap and preserve the entire state reached at dispatch.

The independent byte rules characterize extremal prefix matches at offsets.
`byteSearches_iff_byteSearch` connects those rules to the executable scan.
`stringSearches_iff_stringSearchAt` lifts the agreement to the argument
checks, result or error, and reached state. The ordinary builtin invocation,
frame, and module agreement theorems compose the rules with argument
preparation, including an operand error that prevents dispatch.
[Proof headers](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringSearchChecks.lean)

The pinned spec describes the indexing convention, first or last occurrence,
and the two miss policies. Its string elements may be bytes or UTF-16 code
units. Pinned Go supplies the concrete UTF-8 byte offsets, signed bound
width, validation order, and empty-needle behavior. CPython uses code point
indices and accepts the tested wider and Boolean bounds. With an empty
needle and a start beyond the end or a reversed window, CPython reports a
miss. The differential controls compare source-visible results and reached
effects. The checked representation continues to admit valid UTF-8 strings,
with byte windows inspected internally. Discovery, attribute stores, host
receivers, and bound-method identity and keys remain separate.

[Pinned find spec][spec-string-find] · [Pinned rfind spec][spec-string-rfind] · [Pinned index spec][spec-string-index] · [Pinned rindex spec][spec-string-rindex] · [Pinned Go search][go-string-search] · [Pinned Go bounds][go-list-index-bounds]

## Bound string count

Direct and saved `str.count` calls share the search family's stock preparation
and byte-window rule. Dispatch checks keywords, positional arity, the string
needle, and the start and end bounds in that order. Missing and explicit
`None` bounds select the endpoints. Signed 32-bit integer bounds are
normalized and clipped against the UTF-8 byte length. The method then
preserves the full state reached by call preparation.

For a nonempty needle, the scan visits candidates from left to right and
resumes after the entire match. Each hit skips candidates that overlap it,
and a miss contributes zero. For an empty needle, the result is the
number of UTF-8 units in the window plus one. A valid encoded scalar
contributes one and consumes its full byte width. Each byte that fails to
start a complete scalar contributes one and advances by one byte. This
covers a leading continuation fragment and a truncated trailing scalar,
even when both occur around valid UTF-8 in one window. An empty or reversed
window gives one for the empty needle.

`byteCounts_iff_byteCount` connects the independent occurrence and UTF-8
prefix rules to the executable scan and decoder. The existing
`stringSearches_iff_stringSearchAt` theorem lifts the result through argument
validation and the shared invocation and source theorems. Counts and
dispatch errors preserve the reached store, including when a bound operand
mutates an existing value. A failed operand stops call preparation.

The pinned spec describes counting in a designated substring. It permits
different string element widths and leaves the tested empty-needle and
overlap details implicit. The checked controls follow the pinned Go byte
window and Go's nonoverlapping and rune-count rules. CPython uses code point
bounds, accepts the tested Boolean and wider integer bounds, and returns
zero for an empty needle with reversed or past-end bounds.
[Pinned count spec][spec-string-count] · [Pinned Go count][go-string-count] · [Go 1.25.14 count][go-stdlib-string-count] · [Proof headers](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringSearchChecks.lean)

## Bound string partition and rpartition

Direct and saved calls take exactly one positional string separator.
A saved method retains the original immutable receiver. Shared call
preparation evaluates and expands the reached operands before dispatch.
Dispatch rejects keywords, incorrect positional arity, non-string
separators, and the empty string in that order.

The search covers the entire receiver. `partition` selects the first match
and `rpartition` selects the last, including overlapping candidates. A
match returns the bytes before it, the supplied separator, and the bytes
after it. A miss returns `(receiver, "", "")` from `partition` and
`("", "", receiver)` from `rpartition`. Every successful call allocates a
fresh three-field tuple with a canonical string key cache. Errors preserve
the full store reached after operand evaluation, including argument
allocations and edits. An operand failure prevents dispatch.

`partitionMatch_boundaries` proves that a nonempty UTF-8 separator at a
checked byte occurrence has both endpoints at valid code-point boundaries.
This makes the checked output decodes succeed for all admitted strings.
The string carrier contains well-formed UTF-8. A byte-producing operation
such as indexing into a multibyte scalar can fail before the call if it
would expose an invalid string. The defensive output rejection is
unreachable on admitted values. `stringPartitions_iff_stringPartitionAt`
relates the independent field, failure, and exact fresh-cell rules to the
regular builtin and tuple allocator.
[Proof headers](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringPartitionChecks.lean)

The pinned spec specifies the first and last split and allows
implementations to restrict strings to valid text. It explicitly gives the
forward miss slots. Pinned Go supplies the rightward miss slots and the
concrete validation order. Go and CPython agree on the controls' tuple
contents for valid UTF-8 operands. Subsequent length queries observe
bytes in checked Starlark and Go and code points in CPython. The separate
raw-byte receiver control reaches a partition in Go and uses a whole Unicode
code point in CPython. In the checked evaluator, indexing stops before
separator evaluation.
[Pinned partition spec][spec-string-partition] · [Pinned rpartition spec][spec-string-rpartition] · [Pinned Go partition][go-string-partition]

## Bound string removeprefix and removesuffix

Direct and saved calls use ordinary stock call preparation and take one
positional string. Saved methods retain the original immutable receiver.
The caller evaluates and expands operands in order. Dispatch checks
keywords, arity, and affix type in that order. The tuple alternatives
and optional bounds belong to the Boolean affix tests.

The empty argument and a nonmatching affix return the receiver. A
nonempty match at the selected edge removes exactly its byte width once.
A match for the whole receiver yields the empty string. The checked
remainder is an ordinary immutable UTF-8 value and neither success nor
failure changes the reached language store. The result uses no language
heap cell or sequence-growth check.

`affixRemainder_valid` turns a nonempty prefix or suffix into an anchored
byte occurrence and uses the partition boundary theorem to prove the
remainder's UTF-8 validity. Independent removal rules specify the type
error, empty and missing cases, and the exact retained bytes.
`stringAffixRemovals_iff_stringRemoveAffixAt` gives agreement for the
result or error and the full reached state. The stock call agreement
preserves prior operand effects, and an operand error stops dispatch.
[Proof headers](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringRemoveAffixChecks.lean)

The pinned spec specifies removal at most once and the string type.
Pinned Go supplies positional validation and implements the empty and
missing behavior with byte affix trimming. CPython agrees on the tested
valid-text remainders. A later length query counts code points in
CPython and bytes in the checked evaluator and Go. The raw-byte affix
control distinguishes all three profiles. Go can remove the first byte
of an encoded scalar and return an invalid fragment. CPython indexes
the complete scalar and removes it. Checked Starlark rejects the
fragment-producing index before dispatch. The checked string carrier
contains well-formed UTF-8.

[Pinned removeprefix spec][spec-string-removeprefix] · [Pinned removesuffix spec][spec-string-removesuffix] · [Pinned Go affix removal][go-string-removefix] · [Go 1.25.14 trimming][go-stdlib-removefix]

## Bound string replace

Ordinary UTF-8 source admits direct and saved `str.replace` through the
stock caller. A saved method retains its original immutable receiver.
Call preparation evaluates and expands the reached operands in order.
Dispatch checks keywords, arity, old string, new string, and the optional
count in that order. The two strings are required and the count is a
positional Starlark integer. The pinned 64-bit Go profile converts a
supplied count to a signed native integer. Omission and negative counts
are unlimited. Zero makes no replacements. Count validation precedes
the early return for zero, equal old and new, or absent matches.

A nonempty old string selects the leftmost nonoverlapping byte matches.
A hit advances by the whole old string and replacement text is emitted
without feeding it back into the scan. With an empty old string, the
sites are the start and the boundary after each Unicode scalar, including
the end. An empty receiver has one such site. A finite count takes that
many sites at most. The boundary proof reuses the existing UTF-8 match
theorem for nonempty needles and proves the empty-needle offsets from
the receiver's scalar sequence.

The size pass sums retained gaps and replacement widths before rendering.
The proof equates this size to the exact bytes specified by the splice
rules. A constructed result must fit the existing 65,536-byte ceiling.
Returning the receiver for zero, equal strings, or a miss bypasses the
construction check. The output is a well-formed immutable UTF-8 string
and uses no language heap cell. `stringReplaces_iff_stringReplaceAt`
establishes agreement on the result or reached error and entire store.
The shared call theorem includes operand failure, effects before a
dispatch error, and effects retained on a size error.
[Proof headers](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringReplaceChecks.lean)

The pinned spec describes the nonnegative limit and integer type.
Pinned Go supplies native-width conversion, leftmost nonoverlap, the
empty-needle scalar progression on valid UTF-8, and the exact validation
order. The result-size ceiling is part of the checked profile. CPython
3.13 accepts Boolean counts and the `count` keyword. The same-source
controls also distinguish byte and code-point lengths and the checked
construction limit. Raw invalid UTF-8 remains outside the checked string
carrier.
[Pinned replace spec][spec-string-replace] · [Pinned Go replace][go-string-replace] · [Go 1.25.14 replacement][go-stdlib-string-replace]

## Bound string split and rsplit

Direct and saved `str.split` and `str.rsplit` take zero to two positional
arguments. A saved method retains its immutable receiver. The shared
caller prepares arguments in order and rejects keywords before arity.
Dispatch converts an explicit `maxsplit` to a signed 64-bit Starlark
integer before it validates the separator. Omission of the count and
negative counts allow all splits. An explicit `None` count is a type
error. An omitted or `None` separator chooses whitespace. An explicit
separator must be a nonempty string.

Explicit splitting preserves empty fields from adjacent or edge matches
and returns one empty field for an empty receiver. Zero splits returns
one field containing the receiver. Forward splitting takes the first
allowed nonoverlapping byte matches. Pinned Go's explicit `rsplit`
keeps the requested suffix of the **forward** nonoverlapping matches.
With overlapping separators this can differ from searching from the
right, as CPython does and the spec's rightmost description suggests.
The checked profile follows the pinned Go result in that case.

Whitespace splitting classifies Unicode White_Space as in pinned
Go. It groups runs and omits empty fields. A finite limit keeps the
remaining text from the first adjacent field boundary, including its
spaces on the far edge. With zero, `split` trims only leading whitespace
and `rsplit` trims only trailing whitespace. A wholly whitespace
receiver produces an empty list. CPython additionally treats U+001C
through U+001F as whitespace and accepts Boolean and keyword arguments
in tested cases. Pinned Go reports invalid or empty separators with
the `split` prefix in both methods.

The checked output list has the existing 65,536-element ceiling.
The explicit path checks the exact number of fields before decoding
them. The proof uses the existing replacement site invariant and
UTF-8 boundary theorem for every cut and for the coalesced left
remainder. Whitespace fields are built from valid Unicode scalars.
`stringSplits_iff_stringSplitAt` gives exact agreement on fields,
errors, one fresh list cell on success, and the entire reached state.
The stock call and source theorems account for reached operand effects.

The pinned reverse whitespace implementation computes a native
`maxsplit + 1` capacity before scanning. At the signed maximum this
overflows and panics in the pinned oracle. The checked profile rejects
this case with a capacity error. Other host allocation failures belong
to the Go runtime. Checked planning uses the reached fields. Invalid
UTF-8 remains outside the checked string carrier.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringSplitChecks.lean) · [Pinned split spec][spec-string-split] · [Pinned rsplit spec][spec-string-rsplit] · [Pinned Go split paths][go-string-split] · [Go 1.25.14 whitespace][go-split-space]

## Bound string strip, lstrip and rstrip

Ordinary UTF-8 source admits direct and saved `strip`, `lstrip`, and
`rstrip` through stock call preparation. A saved method retains the
original immutable receiver. The caller evaluates and expands reached
operands in order. Dispatch checks keywords and then arity. The optional
single positional cutset must be a string. Explicit `None` raises a type
error, including for empty receivers.

Omitting the cutset uses the same Unicode White_Space classifier as
checked splitting. In pinned Go, an explicit empty cutset also selects
whitespace. A nonempty cutset supplies a set of Unicode scalars. Each
selected edge is trimmed through the maximal run of members and stops at
the first nonmember. The cutset's order and duplicates have no effect.
The rules preserve the order and bytes of the remaining scalars, including
nonmember whitespace and interior members. The result is an ordinary
immutable UTF-8 string built from the reached scalars.

`stringStrips_iff_stringStripAt` proves exact agreement between the
independent edge rules and the executable trim, including omission,
explicit empty cutsets and type errors. The result preserves the full
store at dispatch and allocates no language heap cell. The shared
source and call agreement accounts for reached operand effects and an
earlier operand failure.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringStripChecks.lean)

The pinned spec describes an optional string cutset and scalar membership.
Its explicit cutset rule would give no removals for an empty set.
Pinned Go's wrapper instead invokes whitespace trimming for that argument.
The checked profile follows Go. CPython's empty cutset leaves the string
intact, explicit `None` selects whitespace, and its whitespace includes
the tested U+001C. The valid nonempty cutset controls agree on the retained
text. CPython's code-point length can distinguish consumers from Go's
and the checked profile's byte length. Raw invalid UTF-8 is outside the
string carrier.

[Pinned strip spec][spec-string-strip] · [Pinned lstrip spec][spec-string-lstrip] · [Pinned rstrip spec][spec-string-rstrip] · [Pinned Go strip][go-string-strip]

## Bound string splitlines

Ordinary UTF-8 source admits direct and saved `splitlines` with stock
argument preparation and the established spreads. A saved method keeps
its immutable receiver. After reached operand evaluation, dispatch checks
keywords, positional arity, and then the optional `keepends` value.
Omission supplies `False`. An explicit argument must be a Boolean,
including on an empty receiver.

Pinned Go treats LF as the only delimiter. Each LF emits a line, even
when its payload is empty, and `True` keeps that LF on the emitted line.
A nonempty final payload emits a line with no final LF. Empty input
yields an empty list. A trailing LF terminates its line without adding a
final empty element. CR stays in the payload, including before LF in CRLF,
so discarding LF from CRLF leaves the CR. Other scalars, including Unicode
line separators and multibyte text, stay intact.

The independent line rules and executable scan agree by
`stringSplitLines_iff_stringSplitLinesAt`. A result within the existing
65,536-slot ceiling appends one fresh list cell. Type and size errors
preserve the full dispatch store and allocate no result. The shared
source and call agreement retains all reached argument effects.

The written spec names LF, CR, and CRLF. Pinned Go's implementation uses
LF only. CPython also splits at the tested NEL, line separator and paragraph
separator, accepts `keepends` by keyword and uses truthiness for the tested
non-Boolean values. Go and CPython accept the fixture with 65,537 lines.
The controls with embedded CR or LF pass the same UTF-8 inputs through
fixture imports in all three evaluators. Escape decoding in ordinary
source string literals and raw invalid UTF-8 remain outside this slice.

[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringSplitLinesChecks.lean) · [Pinned splitlines spec][spec-string-splitlines] · [Pinned Go splitlines][go-string-splitlines] · [Pinned Go positional checks][go-positional-unpack]

## Bound string join

Direct and saved `join` capture the separator's bytes. Receivers and
yielded strings can use either the valid UTF-8 or raw string carrier.
Dispatch rejects keywords, checks for one positional argument, then
acquires the iterator from the reached state. All earlier argument
effects and failures follow the ordinary call rules.

The admitted iterables are lists and tuples in field order, dictionaries
in key insertion order, ranges, and string element views. The scan stops
at the first non-string without reaching another element. Empty strings
count as elements. An empty iterable returns the empty string and a
single element contributes its bytes without any separator. Plain
strings themselves are noniterable.

After validating the yields, the executable computes the exact byte
length and applies the 65,536-byte ceiling before assembly. A reached
type error therefore takes precedence over an oversized result. Assembly
copies each fragment's bytes and inserts the separator between successive
fragments. The complete output uses the ordinary text carrier when the
bytes form valid UTF-8 and the raw Starlark string carrier otherwise.
For example, `"".join("é".elems())` returns `"é"`, and joining
`["A","z"]` with its first element as separator preserves bytes
`41 c3 7a`.

`joinedBytes_toList` proves exact ordered intercalation. The independent
join rules test the length of that byte list and agree with the executable
on the exact value or first error and the full reached state. The call
restores the incoming iterator stack on every exit and allocates no
language heap cell.
[Proofs](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringJoinChecks.lean) · [Raw fragment controls](../../Silmaril/Languages/Starlark/Frontend/Module/RawStringJoinChecks.lean)

Pinned Go appends raw bytes for every string and separator, so both valid
reassembly and invalid output agree with the checked byte observation.
It calls `Done` after iterator acquisition on success and on an element
error. The same-source oracle checks the retained edit and subsequent host
mutation after a type error. Go accepts the 65,537-byte raw result that the
checked cap rejects. CPython's text controls share valid UTF-8 results
and differ on plain string iteration and the tested iterator mutation.
Sets and host iterables remain outside the checked join profile.
[Pinned join spec][spec-string-join] · [Pinned Go join][go-string-join] · [Pinned Go argument checks][go-positional-unpack] · [Raw bytes oracle](../../scripts/starlark/unicode/raw-join-oracle.go)

## Bound string format

The written spec covers escaped braces, automatic positional fields,
decimal positional indices, and keyword fields. Pinned Go also accepts
`!s`, `!r`, and an empty `:` suffix. Named fields leave positional
numbering unchanged. Switching between automatic and explicit numbering
fails at the conflicting field. The checked profile follows pinned
amd64 Go's signed 64-bit selector scan, including fallback to a keyword on
a negative intermediate and wrap when all intermediates stay nonnegative.
[Pinned spec][spec-string-format] · [Pinned Go parser][go-string-format]

The ordinary stock call path evaluates the receiver and all reached argument
operands, then expands supported `*` and `**` operands. A saved method retains
the original template bytes. Within the method, a field ends at the first
closing brace. The first `!` separates the conversion before the parser
considers `:`. Selection precedes specification validation, which precedes
conversion validation and rendering. Exact keyword lookup runs in expanded
argument order, including unusual keys supplied through `**`. On a miss,
the field diagnostics check attribute syntax, then element syntax, then a
nested opening brace. Nonempty specifications and conversions other than
`s` and `r` raise typed faults.

Default substitution and `!s` copy Starlark strings byte for byte, including
raw fragments. Both conversions admit `None`, Booleans, and integers.
`!r` quotes ordinary UTF-8 and raw-byte Starlark strings using the pinned
Go rules. It always escapes double quotes and backslashes. Printable
scalars retain their UTF-8. Named controls use the corresponding
short escapes, other ASCII controls and DEL use `\xNN`, and nonprintable
scalars use lowercase hexadecimal in four-digit `\uNNNN` or eight-digit
`\UNNNNNNNN` escapes. Each failed UTF-8 decode consumes one byte and
renders it as `\xNN`. A valid encoding of U+FFFD is copied as a printable
scalar. The resulting spelling can contain escapes that the current
source literal parser cannot read back.
[Pinned Go quoting][go-string-quote] · [Pinned printability][go-strconv-isprint]

The reusable quote renderer has independent rules for valid scalar prefixes,
malformed bytes, and each escape class. The proof checks the printability
tree's ordering and relates its search to interval membership. The exact
measurement theorem connects its sizing pass to the byte assembly, and
standalone checked quotes obey the same 65,536-byte cap. The data is
generated from Go 1.25.14's Unicode 15.0.0 `strconv.IsPrint`.
[Renderer and proof](../../Silmaril/Languages/Starlark/Functions/Builtins/StringQuote/Thms.lean) · [Table reproduction and exact-byte oracle](../../scripts/starlark/unicode/README.md#string-quoting)

Float spelling and rendering collections, ranges, views, functions and
builtins remain open. A reached excluded value raises a format-value
fault. The same renderer serves [stock repr and str](#stock-repr-and-str).
[String `%`](#string-percent-formatting) also uses the shared rendering pieces.

The executable measures the rendering plan after all reached fields pass,
then compares its byte length to 65,536 before assembling the output. A
later field error can thus take precedence over an oversized output. The
complete result uses the text carrier when valid UTF-8 and the raw Starlark
string carrier otherwise. Dispatch leaves the entire reached store
unchanged on success and on fault. The independent rules describe field
selection, rendering and ordered scanning. Their agreement theorem proves
the exact result or first fault, and the stock call and module theorems
carry this through argument evaluation, frame restoration and publication.
[Format rules and proof](../../Silmaril/Languages/Starlark/Functions/Builtins/StringFormat/Thms.lean) · [Call agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Module agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

Pinned Go also renders excluded values and returns over-cap strings. The
same UTF-8 controls show CPython allowing nonempty format specifications,
`!a` and element access, choosing different repr quotes, and evaluating a
starred argument before an earlier explicit keyword in the tested call.
Raw-fragment controls compare Lean and Go byte observations. Pinned Go's
`elem_ords`, `codepoints`, and `codepoint_ords` remain unchecked.
[Format controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringFormatChecks.lean) · [Unicode and raw quote controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringQuoteChecks.lean) · [Oracle reproduction](../../scripts/starlark/unicode/README.md#string-format)

## Bound string isspace

Ordinary UTF-8 source admits direct and saved `isspace` through stock
call preparation. The call takes zero arguments. Once the reached actual
arguments have been evaluated and expanded, it rejects keywords before
positional arity. A saved method retains the original immutable string.
A successful dispatch returns a Boolean without changing the store.

The empty string returns False. For a nonempty string the scan visits its
Unicode scalars in order and stops at the first nonspace. It uses the
same 25 White_Space scalars already used by checked split and strip.
The pinned spec describes nonempty strings consisting only of Unicode
spaces. Pinned Go uses `unicode.IsSpace`. CPython additionally accepts
U+001C through U+001F. The shared controls import the ASCII line
whitespace through the fixture catalog under the current literal grammar.
Raw invalid UTF-8 and bound callable identity and key behavior remain
outside this slice.

`stringSpaceTests_iff_stringIsSpace` proves exact agreement with the
independent empty, scan and first-nonspace rules for the Boolean and
complete dispatch state. The existing invocation and UTF-8 source
agreement covers invalid calls, reached argument effects and
earlier operand failures.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringIsSpaceChecks.lean) · [Pinned isspace spec][spec-string-isspace] · [Pinned Go character predicates][go-string-character-predicates] · [Go 1.25.14 whitespace][go-split-space]

## Bound string isalpha, isdigit and isalnum

These zero-argument methods share the checked scalar scan used by
`isspace`. Empty strings return False. A nonempty input passes when
every Unicode scalar satisfies the selected class. Direct and saved
calls use the existing operand evaluation and spreads. Dispatch rejects
keywords before checking positional arity. No heap cell is allocated
by the predicate.

The written spec names Unicode letters and digits. Pinned Go supplies
the exact classes with `unicode.IsLetter` and `unicode.IsDigit` from
Go 1.25.14, Unicode 15.0.0. `isalpha` uses Letter (L), `isdigit` uses
Decimal Digit (Nd), and `isalnum` uses their union. Superscripts, Roman
numerals and vulgar fractions fall outside that union. CPython accepts
the tested superscript for digit and alphanumeric checks and the tested
Roman numeral and vulgar fraction for alphanumeric checks. Its newer
Unicode 15.1.0 Letter data also accepts U+2EBF0 in the fixture.

The generated balanced interval trees have kernel-checked bounds and
ordering. The classifier theorem equates tree search with interval
membership. The independent scalar rules stop at the first rejected
scalar and agree with the executable on the Boolean and full dispatch
state. Invocation and source agreement cover invalid arguments and
reached operand effects. Exhaustive differential verification exercises
the classifiers and all three pinned Go methods on each Unicode scalar
singleton. Valid UTF-8 is the checked carrier. Bound callable identity
and dictionary keys remain outside this slice.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringCharacterChecks.lean) · [Table provenance and reproduction](../../scripts/starlark/unicode/README.md) · [Pinned isalpha spec][spec-string-isalpha] · [Pinned isdigit spec][spec-string-isdigit] · [Pinned isalnum spec][spec-string-isalnum] · [Pinned Go character predicates][go-string-character-predicates]

## Bound string islower, isupper and istitle

The three zero-argument predicates use stock direct and saved method
calls. The caller evaluates and expands reached arguments before dispatch.
Dispatch rejects keywords before positional arity. The result is a Boolean
and the full reached store is preserved.

Pinned Go's `islower` and `isupper` first require a fold-cased witness,
defined as an ASCII letter or a scalar changed by `unicode.SimpleFold`.
The selected simple mapping must then leave every scalar fixed. Empty
and entirely uncased input returns False. The checked predicate uses
identity flags for the simple mapping instead of constructing mapped text.

The `istitle` scan tracks whether it has seen a cased scalar and whether
the preceding scalar was cased. ASCII uppercase and titlecase-category
scalars may start a run after a boundary. Lowercase-category scalars
must follow a cased scalar. The remaining uppercase-category scalars
fail immediately. Other scalars reset the preceding flag. The final
seen flag determines the result after a successful traversal.

The written spec describes cased Unicode letters and word-initial title
case. Pinned Go uses the rules above. The differential controls separate
ordinary non-ASCII uppercase title input, the fold-fixed ligature ﬃ,
the simple uppercase mapping of ß, and a combining mark that acts as a
boundary in Go. The independent lookup and scan rules agree with the
executable on the Boolean and full dispatch store. The source and call
theorems cover invalid arguments and reached operand effects.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringCaseChecks.lean) · [Pinned casing implementation][go-string-casing] · [Pinned islower spec][spec-string-islower] · [Pinned isupper spec][spec-string-isupper] · [Pinned istitle spec][spec-string-istitle]

The Unicode 15.0.0 table combines the fold-cased bit, two mapping identity
observations and the title transition class in labelled intervals. It
uses the same proved interval search as Letter and Decimal Digit.
Exhaustive verification covers every valid Unicode singleton in all
three methods and in the contexts that distinguish title transitions and
mapping stability.
[Table provenance and reproduction](../../scripts/starlark/unicode/README.md#casing-predicates)

## Bound string lower, upper, capitalize and title

Direct and saved lower, upper, capitalize, and title use the ordinary zero-argument stock call path. The immutable receiver is captured at selection. Keyword rejection precedes arity. Argument effects and earlier failures remain in the reached store.

The checked implementation uses pinned Go simple mapping targets for each scalar. Capitalize title-maps the first scalar and lower-maps the rest. Lower and upper apply their mapping to every scalar. Title title-maps after a boundary and lower-maps after a cased emitted scalar, then derives the next transition from that emitted scalar.

A first pass computes exact UTF-8 output size. The 65,536-byte ceiling is enforced before the second pass builds the result. Oversize errors retain reached effects and allocate no language heap cell. Independent scalar conversion rules prove the exact result or size error and complete store.
[Proof header](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringCaseConversionChecks.lean) · [Mapping provenance](../../scripts/starlark/unicode/README.md#simple-mappings) · [Pinned Go conversion paths][go-string-capitalize] · [Pinned Go title and upper][go-string-title-upper]

The written spec describes Unicode case conversion. CPython applies full multi-scalar mappings, while pinned Go applies simple one-scalar mappings. Controls distinguish U+0130, sharp s, and the ligature ffi, and test title transitions after emitted mappings. Exhaustive mapping controls compare every valid scalar with pinned Go. The checked conversion methods take valid UTF-8 receivers.

## Bound string elems

The pinned spec gives `S.elems()` an opaque result of type `string.elems`
whose elements are successive one-element strings. Pinned Go uses UTF-8
bytes and exposes length, negative and nonnegative indexing, and iteration
over the view. It rejects slicing and hashing the view and treats even the
empty view as truthy. For `"é🙂"`, the yielded strings carry bytes
`c3 a9 f0 9f 99 82`, one per string. Go renders the invalid standalone
bytes as quoted hexadecimal escapes. Such escapes in its display are
outside the Go text-literal grammar.
[Pinned spec][spec-string-elems] · [Pinned Go method][go-string-elems-call] · [Pinned Go view][go-string-elems] · [Go display][go-string-quote]

The checked caller binds the receiver's immutable bytes and accepts zero
expanded arguments. A reached keyword wins over positional arity. The
view allocates no language heap cell and has no address to freeze. It
supports `type`, `bool`, `len`, indexing, and fresh materialization by
`list` or `tuple`. Materialization uses the existing constructor policy
and takes time and storage proportional to byte length. The view uses the
ordinary checked index normalizer, which accepts exact integer operands.
Pinned Go converts subscripts to signed 32 bits before checking bounds.

Each element is a Starlark `string`. Valid UTF-8 uses the existing Lean
`String` representation, including for ASCII elements. Invalid UTF-8
uses an immutable byte array with an invalidity proof, stored directly
in the value. `Value.stringBytes?` gives the exact contents of either
representation, including through a published binding or a heap element.
[Stock repr and str](#stock-repr-and-str) accept these values. Source
literals continue to produce valid UTF-8 values. Ordinary text indexing and slicing
retain their existing valid-UTF-8 result checks.

Raw strings support type, truth, byte length, indexing, and `elems` itself.
Equality in the admitted domain and canonical dictionary codes agree with
exact string bytes, including for members reached inside collections.
Raw string ordering compares unsigned bytes lexicographically. The view
compares by its bytes with another view and is unhashable. Bound-method
equality and keys follow the existing exclusion.
[Carrier and key encoding](../../Silmaril/Languages/Starlark/Lists/Defs.lean) · [Byte and key agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/StringElems/Thms.lean)

Independent byte rules characterize every emitted string and the order of
materialization. `readStringElems_iff` covers index failure and the exact
byte and reached store on success. `invokes_iff_invoke` composes the rules
with stock argument errors, the exact fresh list or tuple cell, and the
state left by call preparation. The same UTF-8 source exercises direct
and saved methods, both constructors, valid ASCII elements, and raw bytes.
[Checked calls](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Shared source and Lean controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringElemsChecks.lean) · [Go oracle](../../scripts/starlark/unicode/elems-oracle.go)

### Shared element-view cursor

Acquiring an element view starts a fresh cursor at byte offset zero, with
no heap guard or eager materialization. Each advance uses the same
one-byte string constructor as indexing. `stringElemsSuffix_iff` proves
the independent yield rules for every offset. `stringElemsForIn_iff`
composes the cursor and the body's rules on exact outcomes after restoring
the incoming iterator stack, including on break, return, binding failure
and body failure. The standard source and module agreement covers the
checked loops and comprehensions.
[Cursor proof](../../Silmaril/Languages/Starlark/Functions/Builtins/StringElems/Thms.lean) · [Loop agreement](../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean) · [UTF-8 module agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

Unpacking checks the remaining byte count before writing the target node.
Pinned Go reads up to the requested count plus one and calls `Done` before
writing that node. On this immutable view, both report matching counts
and retain earlier sibling writes on a nested mismatch. Positional
spreading appends yields in byte order after explicit positional values.
Both evaluators run all reached operand expressions, validate the mapping
spread first, and bind arity after successful expansion.
[Pinned Go unpack](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L508-L532) · [Pinned Go spreads](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L325-L375)

The same cursor serves `list`, `tuple`, `any`, `all`, `join`, `list.extend`,
in-place list `+=` and dictionary update. Update accepts a view of length
two as a pair. Used as the outer iterator, a nonempty view yields a
plain string first, which fails the pair iterator check. Plain strings
in either storage representation remain noniterable.
[Same-source success and fault controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringElemsCursorChecks.lean) · [Pinned Go observations](../../scripts/starlark/unicode/elems-cursor-oracle.go)

Further byte-aware string operations remain open, including ordinary
concatenation, slicing, membership, text methods and raw
keyword names. The standalone Go dictionary bridge retains its UTF-8 key
family. Other iterable consumers such as `enumerate`, `zip`, `sorted`
and `reversed` still need their checked builtin implementations.
Starlark `bytes` and Go's other string views remain separate families.

## Bound dictionary get and clear

`get` accepts one or two positional arguments. Call preparation evaluates
the receiver, key and any supplied default in order. It rejects keywords
before arity, then reads the live dictionary and validates the key. The
canonical key-code lookup yields the stored value on a hit, including a
stored `None`. A miss yields the supplied default or `None`. An unhashable
key fails even in an empty dictionary. The returned value or default
retains its references, and the lookup preserves the reached store.
[Canonical lookup rules](../../Silmaril/Languages/Starlark/Lists/Comparison/Operational/Defs.lean) · [Builtin agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`clear` accepts zero arguments and returns `None`. It checks frozen status
before active iterators even when the dictionary is already empty. A
successful call empties the existing receiver cell, so saved receivers and
their aliases see the same update and can use the dictionary again.
Publication follows the receiver edge through either bound method.
`dictClears_iff_clearDict` gives the complete guarded update, and
`dictGets_iff_getAt` relates each lookup result and its exact state.
[Guarded edit theorem](../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [UTF-8 entry point](starlark-frontend.md#bound-dictionary-get-and-clear)

The pinned spec says `get` fails on frozen dictionaries and those with
active iterators. Pinned Go permits both reads, as does the canonical Lean
profile. Pinned Go can also fail on a deeply nested tuple candidate after
hashing. The canonical profile uses cached key codes and can return a hit
for that key. The checked methods use canonical lookup, including its
existing key constraints. The standalone [Go lookup profile](starlark-lists.md#dictionary-membership-and-lookup-profiles)
has separate candidate rules. CPython permits the tested clear during
iteration when the loop breaks before advancing again.
[Pinned spec on get][spec-dict-get] · [Pinned spec on clear][spec-dict-clear] · [Pinned Go methods][go-dict-methods] · [Pinned Go lookup][go-dict-lookup]

Discovery, other receiver families,
attribute stores, bound-method identity and bound-method keys remain
excluded, including method keys reached through tuples.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMethodChecks.lean)

## Bound dictionary snapshots

`dict.keys()`, `dict.values()` and `dict.items()` accept zero arguments
and allocate a fresh list in canonical insertion order. Each item tuple
is fresh and uses the checked tuple allocator. The lists and pairs share
the original child references. Choosing a snapshot member retains those
references, including the stored key representation after an equal-key
replacement.

Selection captures the dictionary's address. A saved method reads its live
entries when called, even on a frozen or actively iterated table. A frozen
receiver can yield a writable new list. The ordinary call path preserves
receiver and argument effects before rejecting keywords or arity. A failed
cell read allocates nothing.
[UTF-8 entry point](starlark-frontend.md#bound-dictionary-snapshots) · [Builtin agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`snapshots_iff_snapshotAt` proves exact agreement with the read and
allocation rules. `snapshots_layout` identifies the fresh list address,
the consecutive pair cells for items, and the preserved old heap.
`SnapshotLayout.after_edit` preserves those cells across a successful edit
of the pre-existing receiver, so replacements, insertions and clear leave
snapshot membership and order intact. Later edits to a shared child still
follow its original heap address. Materialization follows the existing
list and tuple allocation policy.
[Proofs](../../Silmaril/Proofs/Languages/Starlark/Functions/Builtins/Snapshots.lean)

The pinned spec and Go both use fresh ordered lists. The same-source
CPython controls explicitly convert the views with `list(...)` for shared
observations. The separate unconverted control sees an insertion through
all three CPython views, while the Starlark snapshots keep two members.
The snapshot agreement concerns the internal Lean heap. These controls
compare source-visible behavior.
[Pinned spec on keys][spec-dict-keys] · [Pinned spec on values][spec-dict-values] · [Pinned spec on items][spec-dict-items] · [Pinned Go ordered rows][go-dict-ordered] · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionarySnapshotChecks.lean)

## Bound dictionary pop and setdefault

Both methods take one or two positional arguments and retain the dictionary
address of a saved receiver. The callee, key and supplied default run
before dispatch. After expansion, keyword rejection precedes arity
checking. The method then uses the live canonical rows reached by those
expressions.

`pop` checks the receiver's frozen and active-iterator guards before key
validation, even for a missing key with a supplied default. On a hit it
removes the first matching cached key code, returns the original value
reference, and leaves the survivors in order. On a miss it returns the
supplied default or raises a missing-key error and preserves the reached
store. `eraseDict` uses the existing guarded edit and `pop` reads the
return value from the original reached table.
[Ordered rule and agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`setdefault` validates the key and looks it up before any mutation guard.
A hit returns the original value and leaves the table untouched. A miss
checks the guards, appends the new key and default in insertion order,
and returns that same value reference. An omitted default inserts
`None`. Both methods share the ordinary freeze edge for a bound receiver.
[UTF-8 entry point](starlark-frontend.md#bound-dictionary-pop-and-setdefault) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

The pinned spec requires `setdefault` to fail on frozen or actively
iterated dictionaries. Pinned Go serves hits on both, and the checked
profile follows that read-first order. Go's pop skips hashing on an
uninitialized empty table. Canonical pop validates the reached key even
there, in agreement with the spec's unhashable-key rule. After initialization
and clear, Go also validates the key. The deep-tuple control distinguishes
canonical code lookup from Go's depth-limited candidate comparison.
[Pinned spec on pop][spec-dict-pop] · [Pinned spec on setdefault][spec-dict-setdefault] · [Pinned Go methods][go-dict-mutate] · [Pinned Go deletion][go-dict-delete]

CPython permits the tested mutations before an immediate loop break.
It returns the fallback on the tested iterated pop miss, and raises a
type error for an unhashable pop key where Lean and Go first report the
iteration guard. CPython returns the supplied fallback for the unhashable
key in both tested empty cases, including after clear. The shared selector
dispatches to the distinct list and dictionary pop rules by receiver type.
Discovery, attribute stores, and bound-method identity and keys remain excluded.
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

## Bound dictionary popitem

`popitem()` takes no arguments. The ordinary call path evaluates and expands
the reached operands before dispatch. A saved method reads the original
receiver's live rows, including edits made by an argument expression.

The method selects the first insertion-order row, even when that row's value
has been replaced. An empty table fails before the frozen and active-iterator
guards. For a nonempty table the frozen guard comes first. After successful
guarded deletion, the method allocates one fresh tuple with the original key
and value references and the ordinary tuple cache policy. Every other row
retains its position relative to the other survivors. Failure allocates no
result tuple and preserves the store reached by operand evaluation.
[Independent rules and exact agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

The pinned spec specifies first-in selection. Pinned Go checks for an empty
table first and deletes by hashing and comparing the selected key again. The
canonical path removes the selected row directly. The deep tuple key control
therefore returns the pair in Lean and reaches a comparison-depth error in Go.
CPython removes the last inserted row, permits the tested removal during
iteration before an immediate break, and raises `KeyError` on an empty table.
[Pinned spec][spec-dict-popitem] · [Pinned Go][go-dict-popitem] · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

Discovery, attribute stores, bound-method identity and keys, and
other receiver families remain excluded from this slice.

## Bound dictionary update

`update` takes zero or one positional argument and accepts ordered keywords.
Ordinary call preparation evaluates the callee and reached operands, then
expands `*` and `**` under the existing checked rules. Excess positional
arguments fail before any update write. The saved callable keeps the original
receiver address and observes the reached heap, including operand effects.

A dictionary input contributes a snapshot of its ordered key/value rows.
Other inputs must have an existing checked iterator. Lists, tuples, ranges
and string element views can be the positional iterable. Each yielded pair
must be an admitted iterable of length two. A dictionary used as a pair
yields its keys. After validating the length, the cursor reads just the two
fields.
The outer and successful pair iterators stay active through later reached
writes, including keywords, then restore the original stack on either exit.
A dictionary used as the positional mapping acquires no iterator guard.

Each element is validated as a pair before attempting its write. Each write
checks the receiver's frozen and active-iteration guards before validating
the key. Overwrite retains the earlier key representation and position.
Fresh entries append in order. The first error retains all prior writes and
operand effects. Explicit keywords and the expanded mapping are written in
that order after positional input succeeds. A repeated keyword fails after
all keyword writes, reporting the first repetition in traversal order.
Success returns `None` without allocating a result cell.
The independent rules and exact agreement cover ordered writes, reached
errors, and the full store after restoring the iterator stack.
[Operational agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

The pinned spec permits positional `None` and describes frozen or actively
iterated receivers as errors. Pinned Go rejects positional `None` and guards
each write, so empty updates succeed even on guarded receivers. A mutable
dictionary can update itself from its ordered row snapshot, while nonempty
self-update reaches a write guard on a frozen or actively iterated receiver.
The checked slice follows Go on these cases and on duplicate keyword writes.
CPython rejects duplicate names during call preparation, so it leaves the
destination untouched. The controls also distinguish CPython's behavior
when the destination itself is yielded as a pair or is already iterated.
[Pinned spec][spec-dict-update] · [Pinned Go update][go-dict-update] · [Go write sequence][go-update-sequence]

Canonical key validation and equality remain in force, including their
existing boundaries with Go's physical probes. Other mapping and iterable
carriers, host attributes, method discovery, bound-method identity and keys,
and opt-in Go backend dispatch remain outside this slice.
[UTF-8 source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryUpdateChecks.lean)

## Dialect and coverage

The spec permits 8-bit or 16-bit string elements. This profile selects
UTF-8 byte lengths, as pinned starlark-go does. For example, `len("é😀")`
is 6 in both. The Lean input uses Unicode text, while Go strings can also
hold invalid encodings. Both reject plain strings as iterable constructor
inputs. Keyword-before-arity rejection follows the pinned Go implementation.
The fixtures compare values, aliases and error categories. The existing
argument-signature and module-failure differences remain recorded in their
guides.
[Strings][strings] · [Pinned Go built-ins][go-library] · [Arguments](starlark-functions.md#argument-binding) · [Modules](starlark-modules.md)

Calls can [spread ranges as positional arguments](starlark-functions.md#argument-binding).
Loops can [unpack items into nested name patterns](starlark-functions.md#loop-target-patterns).
Additional value types include bytes, sets, other iterable views and host values.
The other pinned universal
functions are `bytes`, `dict`, `dir`,
`enumerate`, `fail`, `float`, `getattr`, `hasattr`, `hash`, `int`,
`max`, `min`, `print`, `reversed`, `set`,
`sorted` and `zip`. The coverage guide lists the remaining methods.
[Lazy range subscript reads](starlark-functions.md#lazy-range-subscript-reads) · [Coverage obligations](starlark.md#coverage-obligations)

## Checks

```sh
lake build --wfail +Silmaril.Languages.Starlark.Functions.Builtins.Checks \
  +Silmaril.Languages.Starlark.Binary64.Checks
```

Run from the repository root with Go 1.25 or newer.

```sh
repo="$(pwd)"
oracle="$(mktemp -d)"
git clone https://github.com/google/starlark-go.git "$oracle"
git -C "$oracle" checkout --detach 4f4267fb140d1e8b91c9bce55cee2f809e8840dd
(cd "$oracle" && go run "$repo/examples/starlark/builtins/check.go" &&
  go run "$repo/scripts/starlark/builtins/check.go" &&
  go run "$repo/scripts/starlark/binary64/check.go")
```

[Lean fixtures](../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Go call and constructor fixtures](../../examples/starlark/builtins/check.go) · [Go magnitude and truth fixtures](../../scripts/starlark/builtins/check.go) · [Go binary64 controls](../../scripts/starlark/binary64/check.go)

[builtins]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#built-in-constants-and-functions
[names]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#name-resolution
[strings]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#strings
[list]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list
[tuple]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#tuple
[abs]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#abs
[any]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#any
[iteration]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#iteration
[go-list]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L679-L696
[go-tuple]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1124-L1143
[go-pure]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L179-L227
[go-unpack]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/unpack.go#L207-L239
[go-range]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L827-L879
[go-library]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go
[spec-floats]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#floating-point-numbers
[spec-comparisons]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#comparisons
[spec-booleans]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#booleans
[spec-dicts]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionaries
[spec-hashing]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#hashing
[spec-dict-display]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionary-expressions
[spec-float-conversion]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#float
[go-abs]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L178-L195
[go-float-values]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L473-L521
[go-compare]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1547-L1609
[go-float]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L391-L446
[go-key-insert]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L78-L143
[go-key-display]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L473-L486
[go-key-depth]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1511-L1550

[spec-list-extend]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7extend
[spec-list-clear]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7clear
[go-list-edit]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1346-L1370
[go-list-extend]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L620-L634
[spec-list-pop]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7pop
[go-list-pop]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1446-L1467
[go-list-pop-int]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L374-L398
[spec-list-insert]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7insert
[go-list-insert]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1395-L1422
[spec-list-remove]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7remove
[spec-list-index]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7index
[go-list-remove]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1425-L1443
[go-list-index]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1372-L1392
[go-list-index-bounds]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1339-L1377
[go-stock-list-methods]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L95-L103
[spec-string-elems]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7elems
[go-string-elems-call]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1488-L1504
[go-string-quote]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/quote.go#L235-L259
[go-string-elems]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L619-L666
[spec-string-startswith]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7startswith
[spec-string-endswith]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7endswith
[go-string-affix]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1952-L1990

[spec-dict-get]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7get
[spec-dict-clear]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7clear
[go-dict-methods]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1212-L1235
[go-dict-lookup]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L177-L203

[spec-dict-keys]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7keys
[spec-dict-values]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7values
[spec-dict-items]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7items
[go-dict-ordered]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L256-L284

[spec-dict-pop]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7pop
[spec-dict-setdefault]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7setdefault
[spec-dict-popitem]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7popitem
[go-dict-popitem]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1274-L1288
[spec-dict-update]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dict%C2%B7update
[go-dict-update]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1309-L1317
[go-update-sequence]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2410-L2466
[go-dict-mutate]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1257-L1307
[go-dict-delete]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L285-L339

[spec-string-find]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7find
[spec-string-rfind]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7rfind
[spec-string-index]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7index
[spec-string-rindex]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7rindex
[go-string-search]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2375-L2407
[go-string-count]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1542-L1560

[spec-string-count]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7count
[go-stdlib-string-count]: https://github.com/golang/go/blob/go1.25.14/src/strings/strings.go#L40-L59

[spec-string-partition]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7partition
[spec-string-rpartition]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7rpartition
[go-string-partition]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1884-L1910
[go-string-removefix]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1913-L1926

[spec-string-removeprefix]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7removeprefix
[spec-string-removesuffix]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7removesuffix
[go-stdlib-removefix]: https://github.com/golang/go/blob/go1.25.14/src/internal/stringslite/strings.go#L129-L142

[spec-string-replace]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7replace
[go-string-replace]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1929-L1938
[go-stdlib-string-replace]: https://github.com/golang/go/blob/go1.25.14/src/strings/strings.go#L1139-L1182

[spec-string-split]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7split
[spec-string-rsplit]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7rsplit
[go-string-split]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2061-L2165
[go-split-space]: https://github.com/golang/go/blob/go1.25.14/src/unicode/tables.go#L8570-L8581

[spec-string-isalpha]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7isalpha
[spec-string-isdigit]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7isdigit
[spec-string-isalnum]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7isalnum
[spec-string-islower]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7islower
[spec-string-isupper]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7isupper
[spec-string-istitle]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7istitle
[spec-string-isspace]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7isspace
[spec-string-join]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7join
[spec-string-splitlines]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7splitlines
[spec-string-strip]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7strip
[spec-string-lstrip]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7lstrip
[spec-string-rstrip]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7rstrip
[go-string-strip]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1994-L2025
[go-positional-unpack]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/unpack.go#L207-L310
[go-string-casing]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1605-L1684
[go-string-capitalize]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1469-L1486
[go-string-title-upper]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2027-L2062
[go-string-character-predicates]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1563-L1680
[go-string-join]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1853-L1873
[go-string-splitlines]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2165-L2189

[spec-string-format]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string%C2%B7format
[go-strconv-isprint]: https://github.com/golang/go/blob/go1.25.14/src/strconv/quote.go#L519-L564
[go-string-format]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1692-L1843

[spec-repr]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#repr
[spec-str]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#str
[go-repr]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L966-L973
[go-str]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1090-L1107

[spec-percent-escapes]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string-literals
[spec-percent]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#string-interpolation
[go-percent-number-to-int]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L427-L466
[go-percent]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1525-L1646

[go-float-display]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L435-L471
[go-int-float]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L207-L236
[go-decimal-dispatch]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoa.go#L106-L235
[go-decimal-tie]: https://github.com/golang/go/blob/go1.25.14/src/strconv/decimal.go#L335-L357
[go-decimal-exponent]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoa.go#L381-L418
