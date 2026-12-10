# Python module-entry source profile

The source checker reads the actual module scope analysis and retains a
typed global reference for each read and write. Readers and assignment
targets carry their name and exact access, including an explicit
`global` declaration. An uninitialized name read still carries its key so
the runtime can give the defined lookup outcome.

The plan contains single-name assignments and assertions in source order.
Operands include signed integers, booleans, global reads, addition, floor
division and a single equality comparison. Bare `global` and `pass`
provide the corresponding scope and statement evidence. The plan supplies
operations to the module runtime, which gives the initialized store and
execution outcomes.
[Definitions and translation laws](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Thms.lean)

A list or tuple of signed integer literals can be indexed by a signed
integer literal. The checker adjusts a negative index once by the
sequence length and lowers a successful lookup to an integer operand.
All elements must be integer literals. Out-of-bounds indices, slices,
and dynamic receivers or indices are outside the profile.

Module `if` statements admit Boolean and signed integer literal guards.
Both arms must consist of single-name assignments, message-free assertions
and `pass`, with every operand checked by the scalar profile. Scope analysis
visits the entire statement before this check. Declarations, nested scopes,
and other statement forms in either arm prevent elision.

The translation certifies the decoded truth value and both arms, and emits
the selected actions in source order before the remaining module.
Literal Boolean assertions in an arm lower to the equivalent integer truth
tests. Both runners use their existing transitions, preserving writes before
a failing assertion or lookup and skipping later statements on failure.

The bounded module loop cursor also accepts exact-integer `<` guards and
single-name `+=`/`-=` with a signed literal of magnitude at most 64 in a
loop body or in a supported module `try`, handler, `else`, or `finally`
suite. The checker keeps the lexical module reference; the runner reads
its live value before applying the integer operation and stores only on
success. A missing read is a Python error, whereas a reached non-integer
receiver is outside this profile. Branches can test equality with the residue of a checked scalar
operand modulo a positive literal divisor at most 64. A loop can append
an exact integer to a live stock flat list: the runner saves the receiver
before reading the argument, uses the existing append operation at the
same heap address, and does not record a linked call receipt. Non-stock
receivers are outside the profile. The cursor retains its existing fuel,
loop-depth, break, continue, exhaustion and cleanup rules, and Seeded
carries the reached heap as well as the module names across iterations.
This does not add linked iteration over an arbitrary iterable argument.

The protected call runner shares that update. It can also guard a single
discarded named call on literal text with `if x or y` for two module name
reads of stock scalar values. It reads `x` first and only reads `y` if needed; the leaf runs
only after a true test. In the captured frame, a delivered body error in
the live-name profile tests its handler in the reached module overlay
and captured builtins, not the ambient seed table. An absent filter can
therefore replace the original error before cleanup. In unchanged
`global_scope.py`, the update reads missing `i` and the `NameError`
filter is itself missing; the later source is checked but not executed.

After a checked stock list write, for discarded `___assertEqual(live_name,
[closed integers])` with up to eight display items, the captured runner resolves the helper in the
actual frame before either operand. If it is absent, the list display
is not allocated; a reached stock flat-list value uses the existing
checked list comparison. On unchanged `iter/continue.py` this preserves
`n = 10` and the odd values already appended in the original cell before
the missing-helper fault, or before the helper call in the preamble.

Scalar conditional expressions accept the same literal guards. The checker
validates both operands in the analyzed module scope and emits only the
selected operand. A selected Boolean literal uses the existing Boolean
result of equality with `True`. The resulting value retains its Boolean
type in ordinary and seeded execution. Other operands keep their existing
value and failure semantics. The unselected operand performs no lookup.

The scalar checker folds single equality and inequality comparisons over
closed list and tuple expressions. Leaves are flat sequences of exact
Boolean or signed integer literals. A concatenation must join sequences
of the same kind and its certificate retains their element order. Both
sides of the comparison require certificates, including when their
kinds or lengths differ. Equality compares sequence kind, length and
corresponding values, including Boolean and integer equality at zero and
one. Tuple membership keeps the flat literal profile. The result is an
exact Boolean with no runtime sequence value or allocation.

A message-free assertion can compare `len(sequence)` for equality or
inequality against a checked scalar operand. The sequence uses the closed
list or tuple certificate above. Its elements and intermediate objects
have no runtime uses outside the call. The plan retains the checked global
read of `len` and the exact length. The ordinary namespace reports a missing
`len` or an unsupported function receiver, or raises a defined error for
a noncallable scalar. Seeded execution resolves the current module-first
binding and uses the certified length only with the exact stock `len`
descriptor. It records the call result before checking the right operand.
This path uses the existing explicit seed that already supplies `len`.

Run the CPython 3.13.5 controls and the fixed original inputs with
`python3.13 -I scripts/check-python-sequence-length.py --upstream /path/to/pinned/rigorous`.

The function-aware module checker also accepts tuple or list unpacking
from closed tuple and list displays. Each level must match its target
arity. The leaves are exact signed integers, Booleans or None assigned
to checked module names. The plan uses the existing scalar stores in
left-to-right target order, including repeated names. The intermediate
displays have no escaping references.

Flat tuple or list targets made up of module names can also unpack a
checked RHS in a module or its protected suite. The runner evaluates the
RHS once and checks the reached exact tuple or live list's arity before
storing any name. The left-to-right stores preserve references to list
children and allow repeated names. Too few or too many items raise the
stock `ValueError`, and supported non-iterable primitives raise the
stock `TypeError`. Reached RHS effects survive either failure and are
visible to the handler and cleanup. Starred targets, dynamic nested
targets and arbitrary iterator protocols remain outside this slice.

Unchanged `testassign5.py`, `testassign6.py` and `testassign7.py`
complete with their exception classes supplied explicitly as module
globals or builtin bindings. All four fixed profiles reach the unbound
handler class after unpacking fails. Run the CPython 3.13.5 comparison
and the ordinary/Finite controls with
`python3.13 -I scripts/check-python-sequence-unpack.py --upstream /path/to/pinned/rigorous`.

A single flat module target can also unpack a closed tuple of at most
12 signed integers into fixed names and one starred name. The checker
requires enough items for both fixed segments. The runner allocates
one fresh list for the remainder, even if empty, before applying the
stores in left-to-right target order. There is no runtime `list` lookup
or call receipt. A module prefix can stop before this step or observe
the entire assignment; it cannot observe a partial store from this
closed, non-failing path. Live RHS values, nested starred targets, and
attribute or subscript targets are not selected.

A message-free assertion can combine checked comparisons with `and`.
Each term uses the existing scalar, call, or list-display assertion. The first false
term or reached error ends the assertion and skips the rest. The same
sequence is available in checked protected suites, with their existing
dispatch and cleanup rules. Live dictionary lookups and named calls
retain effects reached before the short circuit or error.

Unchanged `testassign2.py`, `testassign3.py` and `testassign4.py` now
complete in ordinary execution and all three fixed seeded profiles.
A distinct checked module path handles `and` of two to eight stock equality
terms with a two-list tuple message. Message members are module name reads or
flat literal list displays (at most 12 atoms each). The ordinary try/assert
rule evaluates the condition once, short-circuits in source order, and reads
the message only after a false result. The two members are evaluated left to
right in the reached frame. Two live flat lists produce a fresh tuple whose
identity and original list references form the sole assertion argument.
Lookup errors supersede the assertion and retain earlier allocations. A
reached non-list or unprojectable operand remains an executor/profile fault;
unsupported source shapes, such as call-valued message members, are refused.
This path adds no exception class lookup, generic tuple operations, or
protected-suite admission. A module prefix can stop with the assertion
prepared but not yet evaluated; Seeded uses the same atomic assertion step
with no call receipt and uses the actual captured frame when supplied.

The first two lines of `testdicts1.py` exercise the indexed-read
conjunction. Run the CPython 3.13.5 comparison and the ordinary/Finite controls with
`python3.13 -I scripts/check-python-unpack-conjunction.py --upstream /path/to/pinned/rigorous`.
The unchanged `testassign9.py` completes even with no helpers or
builtins, including its final empty-list comparison. The first line of
`testassign8.py` binds its nonempty residual, and its second line completes
using the checked lazy tuple message path. Run the retained starred-assignment
observations and the new CPython 3.13.5 message differential with
`python3.13 -I scripts/check-python-starred-residuals.py --upstream /path/to/pinned/rigorous --output /tmp/residuals.json`
and `python3.13 -I scripts/check-python-list-tuple-assertion.py --upstream /path/to/pinned/rigorous --output /tmp/messages.json`.

The same integer-result assertion path accepts `ord` with one positional
text literal containing exactly one Unicode code point. The checker
certifies the code point, including surrogate code points, before lowering.
The independent `legacyOrdSeed` supplies the stock descriptor. The live
module-first lookup precedes comparison against the right operand. A scalar
mask raises the defined noncallable error and a different callable falls
outside the profile. The call receipt records the integer result before a
right-operand failure, and both heaps keep their incoming contents.
Text arguments of other lengths fail the source check. Run the unchanged
`testord.py` and CPython 3.13.5 controls with
`python3.13 -I scripts/check-python-ordinal.py --upstream /path/to/pinned/rigorous`.

The positional argument checker can emit exact literals for closed signed
integer bit operations and single numeric comparisons. The integer profile
accepts unary sign and complement, bitwise AND, OR and XOR, and nonnegative
shifts. Left shift counts up to 4096 bound compile-time growth. Integer
power accepts a nonnegative integer exponent when the exponent times the
base's magnitude bit length, with a minimum bit length of one, is at most
4096. It emits the exact integer, including `0**0 == 1`. Closed guards
reuse this power check. Comparisons
accept exact Boolean literals and closed integer operands and retain the
Boolean result tag. Each operand is checked in full before a result is emitted.

For a captured module entry, the flat discarded `___assertEqual` call
with two integer literals, or one integer literal and one bare name, uses
the same captured operand delivery as the checked reciprocal path. It
resolves the live callee before the actuals, then reads the actuals in
order and invokes the selected native descriptor. A missing callee or
operand produces no invocation receipt. The helper spelling does not
supply a binding: the module overlay wins, and otherwise only the actual
captured dictionary is read. Run the flat lookup controls with
`python3.13 -I scripts/check-python-captured-native-equality.py`.

The same outer lookup applies to discarded equality calls with a nullary
named call and an integer literal, or a named receiver's `keys()` and a
closed text set (up to eight items of at most 128 code points each). A
missing outer callee runs neither operand. A resolved callee is retained
if the first operand rebinds its name; the second operand is prepared only
after the first returns. The nullary bridge checks the reached published
or escaped linked function and permits simple reads, integer operations,
closure construction, stores and direct linked calls. It uses the existing
executor and its fuel, with captured reads from the reached heap at each
step. Other reached bodies refuse before taking the unsupported step. A
keys call uses existing attribute and descriptor handling; a set is fresh.
Other call shapes and Ordinary/Finite execution retain their existing paths.
Run `python3.13 -I scripts/check-python-captured-nested-equality.py` for
lookup, shadowing, effects, and receipt controls.

For a live saved positional binding, the captured scalar path also accepts
one integer override. The ordinary binder fills defaults and uses the
original slots; literal spreads use the already checked lowering. A direct
adjacent flat tuple comparison uses the selected local tuple return and
retains the publication witness only on settled success. An adjacent
exception expectation reads the reached helper and each actual through the
captured lookup, so an absent class stops before callback entry and creates
no receipt. This does not supply an exception class or extend the protected
or collector paths. Run `python3.13 -I
scripts/check-python-captured-saved-positionals.py` for binder and lookup
controls.

Both runners receive the same literal argument and use their existing
call preparation and delivery. Lookup stays live and module-first. A missing
callee stops before reading arguments, while a noncallable binding is tested
after preparing the arguments. Seeded receipts come from the reached call
path and retain the existing error and result tags. Run the unchanged
`bool-compare.py` and `bitwise_test.py` with the CPython 3.13.5 controls using
`python3.13 -I scripts/check-python-numeric-arguments.py --upstream /path/to/pinned/rigorous`.

A positional call operand can also use closed integer `**` with a
negative exponent of magnitude at most 64 when the nonzero base's
magnitude is a power of two at most 64. The checker uses the exponent's
parity for a negative base and checks that the binary64 encoding decodes
to the exact signed reciprocal. It lowers that value through the existing
finite float literal path for a named call with only numeric literals or
name reads as companions. Captured entry resolves the callee and name
reads in the live globals and the captured builtin dictionary, without
falling back to the independent Seeded builtin table. Captured dispatch
uses only the existing native Seeded descriptors; this path does not enter
a linked Python frame. It does not admit
general float power, a live power operand, an inexact reciprocal, or the
zero-base exception. The
integer-power replay exercises all six unchanged `test_pow.py` prefixes:
`2**-2` reaches a binary64 `0.25` in both legacy namespaces, while empty
builtins still stops at the first missing `___assertEqual`. Run
`python3.13 -I scripts/check-python-integer-power.py --upstream /path/to/pinned/rigorous`.

The Python Core operation `Binary64.trueDivide` takes two integers and returns
an exact finite binary64 value or a typed `ZeroDivisionError` or `OverflowError`.
It rounds the exact quotient magnitude once to nearest, ties to even. A
separate sign preserves negative zero, including after underflow. Overflow
starts at the midpoint between maximum finite and the virtual value
`2^1024`. The rule matches the arithmetic contract of CPython 3.13.5
[`long_true_divide`](https://github.com/python/cpython/blob/v3.13.5/Objects/longobject.c#L4493-L4588).

The module call path checks closed integer operands in a positional
division argument and evaluates the quotient after resolving the live callee.
Each runner carries a finite binary64 value, preserving the exact bits in
returned bindings and seeded receipts. The seeded path enters a same-run
published function with a single finite float through the ordinary binder.
Reached arithmetic errors leave the earlier bindings, heaps and receipts
intact. An argument that raises before call entry produces no outer receipt.
Integer-only closure equality and arithmetic report a profile fault if
reached with a finite float.

The AST emitter reads decimal float tokens from the original source, keeping
the integer coefficient and power of ten. The checker evaluates their exact
rational magnitude and rounds once to nearest, ties to even. The coefficient
binary logarithm and the absolute decimal exponent are bounded by 4096
before exponentiation. A single unary sign is allowed on a positional
literal. Literal conversion preserves signed zero and admits only finite results.

The live seeded equality helper compares finite float/float and int/float
pairs by their exact numeric values. Distinct zero encodings compare equal.
Mixed comparison embeds the integer exactly in the rationals. A failed
comparison retains the two original tags and encodings in its assertion
payload and receipt. Other descriptors keep their own call rules.

Mixed addition in a positional operand accepts one checked closed integer
and one signed finite decimal literal in either order. After live callee
lookup, the runner first rounds the integer to binary64, ties to even.
Integer conversion overflow raises `OverflowError`. The exact dyadic sum
of the converted operands is then rounded once.

Float–float addition in a positional operand accepts two signed decimal
literals whose checked conversions produce finite binary64 operands. The
compiler preserves their source order. Both runners defer the exact dyadic
sum until argument preparation and round it once to nearest, ties to even.
Exact cancellation and opposite zero signs produce positive zero. The sum
of two negative zeros is negative zero, and a sum on the subnormal grid
retains its magnitude bits and sign. At the overflow midpoint or beyond,
CPython produces an infinity. Both runners explicitly stop outside the
finite profile at that operand. A decimal literal conversion that produces
infinity fails checking. Both addition paths use the existing ordered call
preparation and seeded receipt delivery.

Subtraction checks two closed integer expressions with exact unbounded
integer arithmetic. A positional subtraction with a finite decimal
literal on at least one side keeps the source operand order and defers
evaluation until argument preparation. The runner first rounds the
integer operand, if present, to binary64. It then negates the right
operand's exact dyadic value, flips its sign bit for the zero rule, and
rounds the sum once. In particular, `-0.0 - 0` yields negative zero and
`-0.0 - -0.0` yields positive zero. Integer conversion failure raises
`OverflowError`. A finite-operand difference that rounds to infinity
stops at the operand outside the runtime profile. Nonfinite literals
and nonnumeric pairs remain outside the checked source profile.

Multiplication checks closed integer products exactly. The floating path
shares the ordered operand check and integer coercion with subtraction.
It multiplies the resulting exact dyadic values and rounds the product
once to nearest, ties to even. The exclusive-or of the input signs
supplies the result sign, including exact zero and underflow to zero.
Subnormal results use the same rounding rule. Integer conversion
overflow raises `OverflowError`, including when the other operand is
zero. A finite-operand product that rounds to infinity stops outside
the runtime profile. The source profile covers numeric operands.

True division with at least one checked finite decimal literal uses the
same ordered operand witness. The runner converts the integer operand,
if present, before checking the divisor. Thus a value beyond the integer
conversion limit raises `OverflowError` even with a zero float divisor.
After conversion, either zero sign as divisor raises `ZeroDivisionError`.
For a nonzero divisor the runner rounds the exact dyadic ratio once,
ties to even, using the exclusive-or of the operand signs. That sign
also applies to exact zero and underflow to zero. A ratio that rounds to
infinity stops outside the finite runtime profile. Integer–integer true
division uses its exact integer ratio and raises its defined overflow
error when rounding reaches infinity.

Positional floor division and modulo accept two closed integer expressions
from the same integer checker. After live callee lookup, both runners
evaluate the deferred operation as they prepare arguments left to right.
A zero divisor raises `ZeroDivisionError` before call entry. For a nonzero
divisor, the quotient and remainder satisfy `numerator = divisor * quotient + remainder`.
For a positive divisor the remainder lies in `[0, divisor)`. For a negative
divisor it lies in `(divisor, 0]`. These intervals uniquely determine the
floor quotient and the remainder for either numerator sign.

Positional floor division and modulo with one or two finite decimal literals
follow [CPython 3.13.5's float arithmetic](https://github.com/python/cpython/blob/v3.13.5/Objects/floatobject.c).
The runner converts a mixed integer to binary64 before checking for a zero
divisor. Conversion overflow and a zero divisor raise their defined errors.
The finite kernel obtains the truncating remainder and checks that its
binary64 encoding decodes to the exact value. It rounds the remainder's
sign correction once or gives a zero remainder the divisor's sign.
For floor division it rounds the subtraction of the raw remainder, the
division by the divisor, and the correction by one when selected.
The quotient snap uses a binary64 subtraction and a strict half comparison.
A zero input to the snap takes the sign of the original quotient.
The snap checks exact representability of its integral floor. A nonfinite
quotient step stops outside the finite runtime profile. Modulo evaluates
its remainder independently, including when floor division would overflow.

Line 28 of `test_int_float_primitives.py`, `___assertEqual(5 / 2, 2.5)`,
completes in isolation in both helper placements. Ordinary and empty-seeded
execution report the missing helper. The closed integer checker also lowers
the exact sum in line 1, `___assertEqual(4 + 2, 6)`, to an integer call
operand. Lines 1, 3 and 5 complete in isolation in both helper placements.
All 53 unchanged lines complete with `legacyNumericIsinstanceSeed`
in both helper placements. It installs the stock `float` class in the
builtin table and the Boolean assertion helper in the selected placement.
All 24 probes record exact Boolean `True` before the outer helper's
`None` receipt. The mixed and float–float sums, differences, and products
supply finite binary64 `6.0`, `2.0`, and `8.0` respectively. The four
true-division pairs supply binary64 `2.5`. Floor division and modulo
supply integer `2` and `1` for the integer pairs and binary64 `2.0` and
`1.0` for the float-containing pairs. Each placement records 72 receipts.
Instance dispatch uses the live module-first
descriptors. A saved class alias still works after rebinding `float`, and an `int` or `bool`
mask yields exact `False` before the assertion fails. The checked pairs use
exact Boolean, integer and finite float values against stock `bool`,
`int` and `float` classes. Class tuples, arbitrary subclasses, nonclass
arguments and calling `float` as a constructor are outside this profile.

Ordinary and empty-seeded runs stop at the missing equality helper on
line 1. The fixed stock profiles reach the missing Boolean assertion
helper on line 2. Supplying that helper and only the integer and Boolean
classes leaves the `float` lookup on line 4 undefined. The compiler
admits the entire file.
Run the binary64 arithmetic differential with
`python3.13 -I scripts/check-python-mixed-finite-addition.py --upstream /path/to/pinned/rigorous`.
Run the equality and positional arithmetic differential with
`python3.13 -I scripts/check-python-finite-numeric-equality.py --upstream /path/to/pinned/rigorous`.
Run the transport differential with
`python3.13 -I scripts/check-python-division-call-transport.py --upstream /path/to/pinned/rigorous`.
Negative exponent power uses CPython's separate floating power path, which
includes platform libm behavior. Run the quotient differential with
`python3.13 -I scripts/check-python-integer-true-division.py --upstream /path/to/pinned/rigorous`.

A bound `get` on a nonescaping dictionary display can use the checked
scalar operand path. The entire display, key and positional default must
be literals in the integer, Boolean or None profile. The checker validates
all entries and the explicit default even when a key matches. Lookup uses
the last equal key, including Python's shared Boolean and integer key
equality. A miss returns the exact default or None when omitted. The
existing scalar runners deliver the selected value to assignments and
assertions. The three unchanged assertions in `testdicts2.py` complete in
ordinary and seeded execution with no call receipts. Dictionary bindings,
unpacking, and dynamic keys and defaults are outside this profile.
Run the pinned differential with
`python3.13 -I scripts/check-python-literal-dictionary-get.py --upstream /path/to/pinned/rigorous`.

The function-aware runners also bind exact dictionary displays. Entries
use literal integers, Booleans, None or text. Construction follows display
order and replaces an equal key's value while retaining the first key's
tag and position. Every display, including an empty one, allocates a fresh
handle. Aliasing copies the handle and rebinding preserves the old object
for aliases. The shared heap validates each handle and supplies the live
entries for lookup and truth.

A message-free direct equality assertion at module entry compares two live
exact dictionaries after evaluating both operands from left to right. A
display, stock copy call, or tracked dictionary name identifies the
comparison site. The native equality rule ignores insertion order and
uses exact Python key and value equivalence, including Boolean and integer
equivalence. Reached allocations and call effects survive a false
comparison or a later operand failure.

An explicitly supplied stock `dict` binding admits one positional live
exact dictionary. Ordinary call preparation resolves the current
callee, then its argument. The copy allocates a new address with the
same ordered entries and key representatives. It preserves every
earlier heap cell and the source aliases. Subsequent writes to either
dictionary use its own address. The profile represents exact scalar
and text entries. Iterable pairs, general mappings, custom equality,
keyword arguments, and other constructor arities remain outside it.

Subscription of a reached dictionary uses the stock item read, including
a discarded read inside a protected suite and the checked indexed read
of a direct `dict(x)` result. A failed key read retains any preceding
copy allocation. The unchanged `testdicts1.py` completes with explicit
stock `KeyError` and `dict` bindings in either placement. The fixed
profiles stop at lookup of the missing `KeyError` on line 13. Supplying
only that class reaches the missing `dict` on line 16.
Run the CPython 3.13.5 differential with
`python3.13 -I scripts/check-python-dictionary-equality-copy.py --upstream /path/to/pinned/rigorous`.

A direct named `get` can assign its result or supply a positional argument.
The runner resolves the current receiver before preparing the key and
default from literals or live global reads. It reads the explicit default
even on a hit, then returns the stored value or the exact fallback.
A receiver outside the exact dictionary profile stops before argument
preparation. The seeded runner records the reached method operation and
uses its existing helper dispatch, including the exact `None is None`
case. The ordinary runner and empty seed stop at the missing helper on
line 2 of `dict-get.py`. Both supplied helper placements complete its
unchanged first eight lines with twelve receipts. The bound callback below
handles line 9.
Run the pinned differential with
`python3.13 -I scripts/check-python-persistent-dictionary.py --upstream /path/to/pinned/rigorous`.

A direct named `clear` with zero positional arguments keeps the same
handle, replaces the live entries with an empty list, and returns None.
The ordinary runner reports completion and the seeded runner records the
method receipt. The direct call may discard or bind the result. Flat
positional arguments are looked up in order before a stock arity error.
A missing or unsupported receiver stops before argument preparation.
Failure leaves the reached heap and namespace intact. The unchanged
`dict-clear.py` prefix through line 2 completes in all four fixed runner
profiles.
Keyword or expanded arguments remain outside the checked clear slice.
Run the pinned differential with
`python3.13 -I scripts/check-python-dictionary-clear.py --upstream /path/to/pinned/rigorous`.

Exact dictionary displays can also supply a direct positional call
argument. Both runners resolve the callee first and allocate an admitted
display when its operand is reached. Earlier allocations survive a later
argument or invocation failure. A named argument retains its dictionary
handle. The live stock equality helper reads the reached entries behind
both handles. It compares exact key/value pairs independent of insertion
order and retains both ordered entry lists on an assertion failure.

Both stock helper placements complete the unchanged `dict-clear.py`
prefix through line 3. Ordinary and empty-seeded execution clear the
original handle and stop at the missing helper before allocating the
second display. The equality rule covers flat exact dictionaries.
Run the pinned differential with
`python3.13 -I scripts/check-python-dictionary-arguments.py --upstream /path/to/pinned/rigorous`.

A live exact dictionary's `clear` attribute yields a bound callable
carrying the validated receiver handle. A saved method continues to address
that dictionary after a name is rebound. Calls prepare the actual callee
and positional arguments left to right. The bound call checks its arity
before writing the receiver. Ordinary execution and its Finite projection
use the same checked heap update.

An explicitly supplied pinned `___assertRaises` descriptor accepts a stock
exception class and this bound dictionary callable. A match returns `None`
and the seeded runner records the caught error. An unmatched callback
exception propagates. Normal callback completion raises the configured
assertion with the cleared dictionary still visible. Other callable
profiles remain outside this native helper path. The existing fixed
namespaces keep their supplied bindings.

The full unchanged `dict-clear.py` completes with the pinned helpers and
stock `TypeError` supplied in either placement. Line 5 passes `None` as a
positional argument. The callback raises CPython's exact arity error and
keeps the reached receiver. The fixed ordinary and empty-seeded runs
still stop at missing `___assertEqual`. The fixed builtin and preamble
runs reach missing `TypeError` after the equality assertion.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-callback.py --upstream /path/to/pinned/rigorous`.

The same bound operation path supports `get` and `__getitem__` on a live
exact dictionary. The receiver is saved at lookup, and dispatch reads the
entries after all reached arguments. Keys and explicit defaults use the
flat atom profile. `get` returns its default or None on a miss, and
`__getitem__` raises KeyError with the original key. Both check stock
arity before interpreting operands. A positional argument `d[key]` with a
named exact dictionary and a checked key uses the same item read.

The full unchanged `dict-get.py` completes in ordinary, Finite and seeded
practice with the pinned helpers and stock TypeError supplied in either
placement. The ordinary helper projection admits the None singleton
identity used by this pin. Line 9 delivers the stock zero-argument
`get` TypeError to the helper. The four fixed profiles stop at missing
`___assertIs` before the first read.

A checked list or tuple subscript can stand alone or bind a result at
module entry or in a checked protected suite. It prepares the exact flat
receiver before the key. The index uses the common signed offset rule for
integer and Boolean keys. Negative indices count from the end, and a
64-bit index overflow or out-of-range access raises the corresponding
stock `IndexError` with its message. The stock scalar key checks distinguish
`TypeError`. Ordinary and Finite project both completion and the reached heap.

The unchanged `testlists3.py`, `testlists4.py`, and `testtuples10.py`
complete with an explicit stock `IndexError` binding in either supplemental
placement. The fixed namespace leaves that name unbound. Its runs reach
handler lookup and retain earlier allocation. The profile covers flat
displays and witnessed list/tuple values. Slices, arbitrary `__index__`
dispatch, and list mutation are outside this slice. Run the differential with
`python3.13 -I scripts/check-python-sequence-index.py --upstream /path/to/pinned/rigorous`.

A flat list display bound at module entry allocates once after reading its
items in order. Names retain the original allocation witness and reads
validate it against the current contents at the same address. Two equal
displays allocate distinct lists. Flat list equality reads both reached
payloads and uses stock scalar/text equality for each corresponding item.

Checked named receiver calls admit one positional argument for `append`
and `extend`. The receiver is checked before the argument. Append adds
one scalar/text item. Extend copies the reached contents of a flat tuple
or list, including self-extension, and raises the stock `TypeError` for
checked non-iterable scalars. Indexed module assignments can replace a
flat list item using the shared signed index rule. Failure retains the
prior heap and does not perform the failed write. Ordinary and Finite use
the same preparation and heap update.

Unchanged `test_list_assign.py` and `testlists10.py` complete in all
fixed profiles, and `simple-append.py` and `simple-extend.py` complete in
both fixed legacy placements. `testlists9.py` completes with an explicit stock `TypeError`
binding. The protected indexed stores and nested handler in unchanged
`testlists11.py` complete with only the stock `IndexError` supplied in
either placement. Its fixed profiles reach the first failed store and
stop at missing `IndexError` during handler lookup.

A direct named list append can retain a witnessed flat child list.
A child display allocates once at its source position, and indexing the
parent returns the saved child reference. Rebinding a name leaves the
parent and existing aliases linked to the original child. The checked
list comparison uses identity or the live flat contents of reached
children. It checks lengths and stops at the first unequal element.
Comparisons of distinct deeper children and cyclic appends are outside
the profile. Ordered display preparation and the ordinary/Finite
projection retain any earlier child allocations and writes on failure.

Run the differential with
`python3.13 -I scripts/check-python-module-lists.py --upstream /path/to/pinned/rigorous`.

A single indexed module assignment prepares the right-hand expression,
receiver and key once, in that order. A single indexed deletion prepares
the receiver and key. The reached operands go to the existing ordinary and
Finite dictionary mutation. The write uses the live exact dictionary's
handle and retains an equal key's original tag and position. Aliases
observe the write. A missing deletion raises KeyError with the original
key. Operand failures and unsupported mutations leave the effects already
reached, and seeded runs retain receipts from reached operand calls.
Multiple targets and non-exact dictionary targets remain outside this
profile.

A separate module-only profile handles `name[index] += integer` and
`-=` for a live exact flat list and an exact integer old item. The index
is a signed literal with magnitude at most 64, and the RHS is a signed
integer literal. Lookup and the old-item read precede addition or
subtraction. A failed old read does not write; a successful operation
uses the original list address, so aliases see the update and no new
list is allocated. Subsequent checked integer-item reads at the same
source name still check the current receiver and heap. In the unchanged
`test-dict-aug-assign.py`, both fixed legacy placements finish; empty
and captured-builtin runs stop on the missing equality helper with
`a == [2, 2]` already in place. A captured preamble uses its actual
module helper, not an ambient builtin. Dynamic indices, effectful
RHSs, and overloaded item updates are outside this profile.

In a captured Seeded frame, a reached range or missing-key fault from
certain first operations in a checked `try` body uses that frame's live
namespace to resolve named filters. These operations are closed list or
tuple reads at bounded signed integer indices, literal text-key reads of
live module dictionaries, and bounded literal integer-index stores of
literal values into live module lists. The operation still runs once using
the original read or mutation rules. Only the corresponding `IndexError`
or `KeyError` selects the captured handler lookup. Module definitions
shadow the captured dictionary; no ambient exception class is supplied.
Filter order, handler targets, and cleanup retain their existing rules.
Thus `testlists3.py`, `testlists4.py`, `testlists11.py`, `testtuples10.py`,
and `testdicts1.py` retain the reached list or dictionary state and stop
at their first missing filter in captured profiles. Noncaptured runs and
other checked protected-body shapes keep their previous path, except for the
closed unpack profile below.

The same captured filter lookup applies when the first protected statement
is a checked flat unpack of a literal non-iterable or a closed list or tuple
of at most eight items into at most eight module names. It selects the
lookup only after the existing unpack check delivers the corresponding
`TypeError` or arity `ValueError`; successful unpacking does not change the
routing of a later failure. No target is written on a failed unpack, and
any already prepared list remains in the reached heap. The unchanged
`testassign5.py`, `testassign6.py`, and `testassign7.py` therefore stop on
the missing filter, before the handler starts, in captured profiles.
Dynamic sources and starred targets are not part of this filter profile.

The full unchanged `dict-getitem.py` finishes with the pinned equality
and exception helpers and stock TypeError in either supplemental
placement. It inserts and replaces items, deletes one key, checks the
reached dictionary, and catches the zero-argument item method error.
The fixed ordinary and empty-seeded profiles stop at missing
`___assertEqual` on line 2. Both fixed legacy placements reach missing
`TypeError` on line 11 with the earlier mutations in place.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-reads.py --upstream /path/to/pinned/rigorous`.

Checked positional arguments admit a single `in` or `not in` comparison
with a flat key operand and a name introduced by a checked dictionary
display or alias. The key is prepared before the receiver and both are
reached before membership checks the live dictionary. The same lookup serves the bound stock `__contains__`
and the explicitly supplied pinned `___assertIn` and `___assertNotIn`.
It compares keys using the same equivalence as indexed reads and writes.
An exact dictionary used as a key raises the stock unhashable TypeError.
A failed membership assertion carries the probe key and live receiver.
Other key types and user-defined membership remain outside this profile.

The unchanged `dict-contains.py` completes with the pinned membership
and truth helpers in both supplemental placements. All four fixed runs
stop at missing `___assertNotIn` on line 2.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-membership.py --upstream /path/to/pinned/rigorous`.

Checked positional `not` accepts an exact dictionary display or a name
introduced by a checked dictionary display or alias. It evaluates the
operand once and validates the live handle before testing emptiness.
The explicitly supplied stock `bool` descriptor and pinned truth helper
share that query. A nested named call with a checked dictionary display
resolves the actual callee before allocating its argument. Argument
allocation and earlier effects survive a later call or assertion error.
A dictionary truth assertion retains the reached dictionary as its error
payload. The pinned identity helper also compares Boolean singletons and
retains the pair on failure.

The full unchanged `dict-bool.py` completes with the pinned identity and
truth helpers and stock `bool` in either supplemental placement. All four
fixed profiles stop at missing `___assertIs` before the first display.
User-defined truth and broader expression forms remain outside this
profile.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-truth.py --upstream /path/to/pinned/rigorous`.

The bound stock `update` uses the saved exact-dictionary receiver and its
reached entries after positional argument preparation. With one live exact
dictionary source, insertion follows source order and keeps the target
key's original tag and position on a replacement. No arguments leave the
receiver intact. A `None` operand or excess arguments raise the stock
TypeError and retain reached operand effects.

A checked positional tuple can carry stock exception classes from ordered
live name reads. The explicitly supplied pinned `___assertRaises` uses the
same stock ancestry rule for a single class or a tuple when its callback is
a checked bound dictionary method. It records the matched error and
propagates an unmatched error. A normal callback result leaves its effects
in place before the helper assertion.

The full unchanged `dict-update.py` completes with stock helpers and
exception classes in either supplemental placement. Fixed ordinary and
empty-seeded runs stop at missing `___assertEqual` on line 5. Both fixed
legacy placements proceed to missing `TypeError` on line 10.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-update.py --upstream /path/to/pinned/rigorous`.

Bound `update` also accepts checked two-level list and tuple displays.
The source checker recognizes a nested sequence display and prepares
its scalar literals and live name reads in display order before invoking
the saved method. The native update validates each item at its turn.
Exact inner lists and tuples supply their ordered fields, and an exact
text item supplies its Unicode code points. A nonsequence scalar raises
TypeError and a sequence of the wrong length raises ValueError, with
CPython's zero-based item index. Every completed pair uses the existing
dictionary insertion and retains its write on a later failure. Ordinary
and Finite agree on the reached heap and seeded execution retains the
call result or caught error.

The full unchanged `dict-update-iterable.py` completes with the pinned
equality helper in either supplemental placement. Ordinary and
empty-seeded execution stop at missing `___assertEqual` on line 5 after
all three updates. The two fixed legacy placements also complete the
equality assertion. The profile covers temporary displays and flat exact
tuple values. Arbitrary iterators and mapping protocols, keywords, and
general list or tuple identity and escape remain outside this slice.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-update-pairs.py --upstream /path/to/pinned/rigorous`.

An explicitly supplied stock `list` descriptor allocates a fresh flat list
from an exact flat tuple, the ordered keys of a live exact dictionary,
or zero arguments. A heap-backed tuple requires its existing witness.
Conversion reads the tuple's ordered contents and keeps any saved tuple
or list aliases intact. Equal-key dictionary replacements retain the
original key representative, and later dictionary mutations leave earlier
list copies intact. Flat scalar and text argument displays use the same
ordinary and Finite allocator. The pinned equality helper compares ordered
list elements and retains both list identities on mismatch.

The unary stock `type` descriptor validates the allocated flat list and
returns the stock `list` class. The pinned helper compares the supported
stock `list` and `object` class tokens and retains both tokens on mismatch.
General iterable conversion, list mutation, and tuple identity observation
through conversion remain outside this profile.

The unchanged `dict-list.py` and `tuple-to-list.py` complete with their
stock descriptors and pinned helper supplied explicitly in either placement.
The fixed tuple profile stops at the unbound `list` name on line 1.
Run the differential with
`python3.13 -I scripts/check-python-dictionary-list.py --upstream /path/to/pinned/rigorous`.

The bound exact `dict.keys` method saves its dictionary receiver. Each
nullary invocation allocates a fresh view that refers to that receiver,
so deletion and insertion through any alias are visible
after rebinding the original name. Stock `set(view)` reads the dictionary
at conversion and allocates a separate set. `set()` allocates an empty
set. The exact dictionary key profile already validates hashable scalar
and text keys and retains the original key when an equal key replaces it.
Set comparison in the pinned equality helper is independent of insertion
order and uses the same key equivalence. On mismatch its payload retains
the two allocated sets in operand order.

The module argument checker also admits a named call with one positional
argument produced by a checked bound dictionary call. It saves the outer
callable before evaluating that argument, and preserves the reached heap
if lookup, preparation or invocation fails. Ordinary and Finite execution
share the new view and set allocation and check the same stock arity
errors. General view iteration and set algebra, arbitrary iterable set
construction, and set mutation remain outside this profile.

The unchanged `dict-keys.py` completes with stock `set` and the pinned
helpers supplied explicitly in either supplemental placement. The four
fixed profiles keep their existing bindings. Run the differential with
`python3.13 -I scripts/check-python-dictionary-keys.py --upstream /path/to/pinned/rigorous`.

The exact `dict.values` method uses the same live view handle and stores
the values kind with the saved receiver. Conversion walks the current
entries in dictionary insertion order and selects their values. Stock
`set(view)` deduplicates equal atoms, including equal Boolean and integer
values, keeping the first representative. Later writes through a
dictionary alias affect subsequent conversions from the same view.
A previously constructed set retains its own members.

The source bridge recognizes set displays. In checked module call
arguments, a flat set display accepts the same ordered scalar and text
leaves and name reads as the flat list display. All its members are read
before hash validation and allocation, and a failure keeps the effects
of earlier call operands. The stock diagnostic is represented for a
live dictionary, flat list, set or keys view used as an unhashable member.
General iteration and hashing, and dictionary values containing child
object handles remain outside this exact atom profile.

The unchanged `dict-values.py` completes with the stock `set` descriptor
and pinned helpers supplied in either supplemental placement. Run the
differential with
`python3.13 -I scripts/check-python-dictionary-values.py --upstream /path/to/pinned/rigorous`.

The bound exact `dict.items` method uses the same live view handle. Stock
`set(view)` reads the reached dictionary in insertion order and projects
each entry as an ordered key-value tuple. Checked set displays can also
prepare one tuple layer of scalar and text components. A previously
allocated flat tuple can be supplied by name with a live heap witness.
Stock set equality uses exact tuple length and component order, and
deduplicates equal tuples with the same Boolean and integer equivalence
used for dictionary keys. Atoms and tuples are distinct set members.

The display reads its operands before checking hashability. An unhashable
component inside a tuple raises the stock error and retains earlier call
effects. Nested tuples, arbitrary hashing and set algebra, and
observation of set-member object identity remain outside this profile.
The full unchanged `dict-items.py` completes with stock `set` and the
pinned helpers in either supplemental placement. Run the differential with
`python3.13 -I scripts/check-python-dictionary-items.py --upstream /path/to/pinned/rigorous`.

A checked dictionary display can be the receiver of a stock dictionary
view method. The operand evaluator allocates the receiver once before resolving
the attribute. A saved method or returned view retains that dictionary's
address. A call prepares the receiver and bound method before its arguments,
and the reached heap carries the receiver and completed argument effects
if a later lookup or arity check fails. An enclosing call resolves its own
callee before evaluating a literal-receiver argument. Ordinary and Finite
project both successful receiver reads and failures through the reached heap.

Difference, intersection, union and symmetric difference work on live
keys and items views and exact stock sets in module assignments and call
arguments. The evaluator saves the left operand, evaluates the right
operand once, and reads both live payloads at dispatch. A successful
operation allocates a fresh set, and a failed operation retains all
reached operand effects. The checked members are integers, Booleans,
`None`, text, and flat tuples of these members. The result records membership and the
retained representative for each member, with no set iteration order
claim. Union keeps the left representative. Intersection takes the
representative from the smaller operand and, on equal sizes, from the
view in a mixed pair or the right operand when both are sets or both are
views.

Both full unchanged `dict-set-keys.py` and `dict-values-set.py` complete
when supplemented with stock `set` and the pinned helpers. The fixed
namespaces are unchanged. The receiver profile checks exact dictionary
display entries. Computed entries, general iterable operands and
values-view algebra are outside this profile. Run the fixture and
reached-state differential with
`python3.13 -I scripts/check-python-dictionary-view-receivers.py --upstream /path/to/pinned/rigorous`.

The function-aware checker can omit an `if` whose closed guard selects an
empty arm or an arm of `pass` statements. The otherwise unsupported arm
must contain only passes or syntactically checked raises. Its exception
names and calls are unreachable. A selected raise or a guard whose
evaluation falls outside the checked profile reports `statementProfile`.
The existing literal-arm lowering handles assignments and assertions.

Closed guards compose integer operations, exact singleton identity,
Boolean selection, and ordered comparisons. Finite float addition and
comparison use the library's binary64 semantics. Text comparison follows
Unicode code-point order, and truth of a literal dictionary requires a
checked text key and literal value at every entry. Boolean selection
retains the selected value's tag. The checker validates every operand and
comparison link, including skipped ones. Bitwise inversion requires an
integer because CPython 3.13.5 warns on Boolean inversion. Emission adds no
instructions, runtime allocations or receipts. Run the four pinned inputs and the
CPython 3.13.5 controls with
`python3.13 -I scripts/check-python-closed-guards.py --upstream /path/to/pinned/rigorous`.

A module `try` can be lowered to its normally reached statements when the
protected and else suites contain only `pass` and exact scalar literal
writes. The checked shape has one bare handler with the same grammar, or
a finally-only clause. The handler contributes no writes. The protected
writes precede the else writes, and the cleanup sees both. The cleanup
uses the existing scalar assignment and assertion rules. A reached
cleanup failure preserves earlier writes, stops the remaining cleanup
and module statements, and leaves both heaps and prior receipts intact.
Boolean literal assignment uses the existing tagged scalar result in
both runners.

The five unchanged no-exception `try` fixtures exercise the handler,
else, and finally combinations. Their fixed profiles stop at the
missing assertion helper after producing the exact Boolean flags.
`try-finally-no-exception.py` also completes in both opt-in placements
of the stock truth helper. Run the CPython 3.13.5 controls and exact
pins with `python3.13 -I scripts/check-python-normal-try.py --upstream /path/to/pinned/rigorous`.

Checked exceptional cleanup admits suites of passes, literal or name-read
assignments, and assertions over the same atoms and single scalar equality
or inequality comparisons. A checked `try` can have a `finally` suite,
ordered named handlers followed by an optional bare handler, or both.
Both module runners commit
successful actions in order. A reached Python error skips `else` and selects
the bare handler when present. Cleanup starts from the reached namespace.
Normal cleanup restores the pending completion and a cleanup error replaces it.
Profile failures stop outside Python exception transfer.

Both runners settle the reached bindings before returning the final completion.
Scalar and raise suites preserve both heaps, seeded builtins and earlier call receipts.

A module try suite also admits a checked named positional call at an
assignment, expression, or assertion site. The ordinary module stepper
keeps the active call continuation in its suite state. The seeded runner
uses the existing named call dispatcher and transfers the reached heap,
namespace, and receipts even when the call raises. A failed call leaves
its assignment target as it was. The protected suite alone selects
handlers. A handler or else failure proceeds to cleanup with its reached
state. The pinned fail helper raises an assertion with an empty text
message by default, or with its one supplied exact text argument.

In the standalone module runner, a directly reached nullary stock
`__next__` assertion on an exhausted tuple iterator in a protected suite
witnesses a fresh `StopIteration` with no active exception. The runner
retains the reached cursor and allocates one exception identity in the
shared heap. The handler binds that object. Reading `name.__context__`
in a checked call suite returns `None` only for a live exception witness
of absence. The assertion forms `name.__context__ is None` and
`name.__context__ is not None` use the native attribute query and the
existing singleton identity evaluator. Payload-only exceptions have
untracked context and fail this observation outside Python exception
transfer. Explicit re-chaining of a tracked exception remains outside
the checked profile.

A checked module suite can use the same indexed store or deletion as a
top-level statement. It prepares a store's RHS, receiver, and key in
that order. Earlier writes and any effects of reached operands survive
a failed mutation. The reached Python error then uses the existing
handler lookup, target binding, cleanup and propagation rules.

The module checker admits one nested try using the same checked leaf
suite. The inner try inherits any active exception, replaces it while
an inner handler or exceptional cleanup is active, and restores the
enclosing exception on normal resumption. An unhandled inner failure
reaches the outer phase with the resulting heap and namespace. A
direct iterator exhaustion only witnesses absent context when no
enclosing exception is active. General exception chaining observation
and a second nested try remain outside this profile.

Bare raise in a reached handler or exceptional cleanup carries the
pending exception unchanged. An inactive bare raise still produces the
checked `RuntimeError`. Handler targets are deleted on exit, and normal
cleanup retains the carried exception and all earlier effects.

The unchanged `testtuples5.py` completes with explicit stock `iter` and
`StopIteration` in both placements. The left operand on line 6 exhausts
the iterator. The handler sets `z = 7`, observes absent context on line 10,
and removes its target binding before the final assertion. The ordinary,
Finite, and seeded differential checks the reached cursor and call
receipts and covers bare reraise and the untracked/nested boundaries.
Run it with
`python3.13 -I scripts/check-python-bound-iterator-assertions.py --upstream /path/to/pinned/rigorous`.

An exceptional suite can raise a named stock exception class, call that
class with zero positional arguments and immediately raise the result, or
raise an already supplied exact exception instance. Class normalization and
the explicit zero-argument constructor deliver the same class and empty
argument tuple. A supplied instance carries its exact payload through name
reads and aliases. The checked instance payload covers empty arguments for
the supported stock classes and one exact text argument for `Exception`.
General exception identity comparisons and traceback observations remain outside the profile.

The runner saves the live callee before evaluating any argument. A module
binding masks the builtin fallback, and a saved alias survives rebinding.
A missing name or invalid named raise operand produces its defined error.
A standalone module-level `raise name` uses the same live lookup and
normalization and delivers its exact error with the reached namespace.
In unchanged `support_exception.py`, each fixed profile retains `s = 1`
and reports missing `TypeError`. Supplying the stock class separately
delivers a `TypeError` with empty arguments. The raise emits no call
receipt.
An explicit call to a known noncallable value produces the call's own
defined error. Immediate constructors emit no separate module receipt.
General callable constructors, standalone instance construction, nontext
stock arguments and explicit causes remain outside this checked path.

The unchanged `testassert1.py` uses the existing scalar truth rule for
its opening direct Boolean assertion. The protected assertion failure
precedes the named raise. The ordinary and empty seeded profiles reach
`NameError:AssertionError` during handler lookup, and both fixed supplied
profiles finish with `x = 5`. Run the differential with
`python3.13 -I scripts/check-python-named-exception-raise.py --upstream /path/to/pinned/rigorous`.

A named handler resolves its class from the reached namespace only after a
defined error. Lookup stops at the first matching arm or first failed class
lookup. The checked ancestry relation uses the represented stock classes.
Missing names and invalid class bindings replace the pending error. If
every class misses, the original error and payload remain pending. Cleanup
runs with that reached state and can replace the pending error. Tuple
filters, general handler expressions and exception chaining are outside
this observation profile.

A selected named handler can bind an explicit stock exception instance,
an empty `AssertionError`, or a missing-name `NameError` with its message
to its module target. Reads and aliases carry
the exact class and arguments. On either exit from the handler, the runner
removes the module target before cleanup, even if the handler assigned it
again. Earlier bindings of that name are discarded, aliases retain their
payloads, and the seeded lookup resumes builtin fallback. A selected
target for a runtime error with no represented instance is outside the
execution profile. The checked rules make no instance identity observation.
In unchanged `testtry1.py`, the protected suite completes, both handlers
are skipped, and else and cleanup leave `x = 5`, `y = 6`, `z = 7`. Run
`python3.13 -I scripts/check-python-handler-targets.py --upstream /path/to/pinned/rigorous`.

The protected suite of a standalone module-level try can use bare
`raise` when no exception is active. It produces Python's no-active-exception
`RuntimeError`. If the suite inherits an active exception, bare re-raise
carries that exception unchanged.
The unchanged `testtry2.py` reaches `NameError:x` in cleanup under the fixed
profiles after lookup of `RuntimeError` fails. It finishes normally when the
stock class is supplied separately. Run the differential with
`python3.13 -I scripts/check-python-typed-handlers.py --upstream /path/to/pinned/rigorous`.


Both unchanged raise pins reach their bare handler and cleanup. Under the
fixed profiles they stop at the first missing `___assertTrue`. A separate
seed supplying stock `Exception` and the Boolean assertion helpers exercises
normal completion. The opt-in `___assertFalse` rule accepts an exact Boolean
and retains it in a failed assertion's payload.
Run the CPython 3.13.5 checks with
`python3.13 -I scripts/check-python-stock-exception-raise.py --upstream /path/to/pinned/rigorous`
and
`python3.13 -I scripts/check-python-exceptional-cleanup.py --upstream /path/to/pinned/rigorous`.

Checked call operands can carry exact text code points, including
surrogates. The ordinary executor transports that tag through argument
preparation. The seeded runner uses its existing live module-first lookup
and call order. The `legacyTextSeed` profile supplies stock `str` and
`bool` alongside the equality and Boolean identity helpers.

Stock conversion covers zero arguments or one scalar or text argument.
Text and Boolean results retain their exact tags. An integer rendered by
`str` must fit within 640 decimal digits, the minimum enabled CPython
3.13.5 digit limit. Text helper equality compares code points and a failure
carries both exact text operands.

A module assignment can bind a checked text literal. A name assignment
reads the live binding and keeps its exact text value across subsequent
rebinding of the source name. An unsuccessful alias read keeps the
destination's prior binding. These assignments leave the closure and
list heaps intact and produce zero receipts. The text carrier represents
contents. Identity on text aliases and on separately evaluated literals
requires provenance outside this profile.

The complete unchanged `immutable-alias.py` finishes with the legacy
equality helper in either stock placement. Each run keeps all six user
bindings and ten successful helper receipts. The ordinary and empty seeded
profiles reach the first missing equality helper with `x = 2` and
`y = 1` still bound.

Run the unchanged conversion pins and CPython 3.13.5 lookup and diagnostic
controls with
`python3.13 -I scripts/check-python-text-conversions.py --upstream /path/to/pinned/rigorous`.

A checked module guard of the form `if not (left == right): raise E("message")`
can compare exact text operands when at least one is a slice. Receivers and
plain operands are live module names or validated text literals. Bounds and
step are omitted, `None`, or integer literals with optional unary minus.
Negative explicit bounds are relative to the code-point length and clip to the direction's
valid endpoints. A negative step has default stop `-1`, which differs from
an explicit `-1`. Selection keeps the indices at exact stride offsets from
the normalized start, in increasing or decreasing order.

The guard evaluates operands from left to right. A reached zero step on
text raises `ValueError("slice step cannot be zero")` before later operands.
Equality skips the entire raise arm. Inequality checks the exception name
and reports a missing name. A reached exception constructor remains outside
the profile. The checked operation changes neither heap and creates zero
receipts. It uses code-point indices and exact content equality.

Both runners complete the unchanged `test_string_slices.py` through its
last comparison with only `a` bound. The pinned replay and CPython 3.13.5
controls also check clipping, reverse defaults and explicit stops, non-ASCII
code points, and the residual state after a failed read or zero step.

A checked stock assertion can use integer subscripts and literal slices
on exact text. The same module and protected suite path accepts
`partition` and `rpartition` on literal text with one prepared positional
separator. Partition searches code points from the selected end and
returns the stock flat tuple, including the direction-specific result
when no separator matches. Empty separators and non-string arguments
raise their stock errors. Flat tuple comparisons reuse exact element
equality. Supported scalar, text and live list comparisons share the
existing stock value rules.

Binary `and` and `or` keep the selected operand and skip the other
operand when its evaluation is unnecessary. The final condition uses
the reached stock truth value. A checked text message is evaluated only
after a false condition. Its own error takes precedence and its reached
heap is kept. Otherwise the existing assertion error carries the exact
text. The ordinary and Finite rules agree on outcomes and reached heap.

The unchanged `teststrings7.py` completes in all fixed profiles.
`teststrings4.py` and `teststrings9.py` complete when their standard
`TypeError` handler has an explicit binding. The fixed profiles reach
that missing handler after the stock partition error. Run the full pins
and CPython 3.13.5 reached-effect controls with
`python3.13 -I scripts/check-python-text-assertions.py --upstream /path/to/pinned/rigorous`.

A separate module-only `rsplit` path accepts a literal string receiver (at
most 128 code points), a literal explicit separator (at most 32 code points)
and an optional positional literal count in `[-128, 128]`. With an explicit
separator, omitted counts and negative counts mean unlimited; zero keeps the
whole receiver, and positive counts consume non-overlapping matches from the
right. Empty fields are retained. Explicit Unicode separators match exact
code points, not classes of whitespace. Omitted or `None` separators (including
Python's Unicode whitespace rules), keywords, dynamic arguments, and wider
operands remain outside this source profile.

The checked module forms are a discarded call or `rsplit(...) == [...]`
with a bounded flat literal display and an optional independently checked
`rsplit` message. A nonempty separator produces one fresh list. An empty
separator raises `ValueError("empty separator")` without allocating, even for
count zero. The comparison allocates left then right. Only a false comparison
reaches the message call: its failure wins or its fresh list becomes the sole
`AssertionError` argument. No call receipt or provisioning is added. The
unchanged `teststrings5.py` completes in the empty namespace. Run the physical
prefixes, reached-state and CPython controls with `python3.13 -I
scripts/check-python-text-rsplit.py --upstream /path/to/pinned/rigorous
--output /tmp/rsplit.json`.

Module assertions also accept closed exact-bytes comparisons. The source
bridge emits literal octets directly, including NUL and values above 127.
Operands are bytes literals or concatenations of such expressions; the six
order and equality operators compare octets unsigned and lexicographically.
A successful link carries its previously evaluated right operand to the
next link; a false link stops the chain. The checker still validates the
complete chain. `not` uses the existing checked truth operand. A bytes
message is evaluated only on failure and is retained as the sole bytes
argument of `AssertionError`, without text conversion. There are no heap
cells, calls, or namespace reads for the closed bytes operands themselves.
This does not add general bytes expressions to function bodies, methods,
constructors, repetition, identity, or mixed-type comparisons.

The regression `scripts/check-python-exact-bytes.py --corpus /path/to/rigorous`
checks all physical prefixes of unchanged `original/k-python/programs/testbytes1.py`
(SHA-256 `14930fca00ab041c8611cdc613272a81717ffa03b520f8abc741dd6857669580`)
against CPython 3.13.5 and Ordinary, Finite and Seeded. Supplied controls
exercise unsigned comparison, lazy messages and retained writes separately.

A message-free module assertion can compare live flat lists in one to five
`==` links with at least one named list slice. Other operands are module
names or bounded flat literal displays. Bounds follow the checked text-slice
syntax (omitted, `None`, or exact signed literals), and projection uses the
same in-bounds, ordered indices. A reached flat list may have at most 128
members. The slice reads the current heap witness, including writes through
aliases, and allocates a fresh outer list even for a full or empty slice.
Missing receiver lookup precedes a zero-stride `ValueError`; neither case
allocates. Nested, oversized, or non-list receiver values are model refusals
on this path. Dynamic bounds, identity comparisons, assertion messages,
slice targets and calls on a slice do not gain admission.

Each link compares the reached operands, with the right operand carried
into the next comparison without re-evaluation. False and faults skip the
tail but retain allocations already made. Ordinary, Finite and Seeded use
the same chain; Seeded uses live module and captured-frame resolution and
emits no call receipt. All seven physical prefixes of the unchanged
`testslice.py` complete with empty builtins. The pinned CPython and reached
heap controls are in `scripts/check-python-live-list-slice.py`.

A one-arm module guard `if A is B` or `if A is not B` (optionally negated)
can use the same flat-list operands and a single checked `raise Name(...)`
branch. Both operands are evaluated once, left to right. Identity checks
live list addresses, not element equality: independent displays and slices
have fresh addresses; rebound aliases keep their original address. A lookup
or slice error leaves its reached heap and skips the branch; a false test
also skips it, without resolving the exception name. A true test uses the
existing checked raise constructor and the reached namespace. There is no
fallback to an ambient class, no arbitrary call, and no synthetic binding
or receipt. Multi-link identity chains, other suites, and non-list or
non-flat operand values are outside this guard profile. The unchanged
`test_list_identity.py` completes with empty builtins while allocating two
separate lists. Replay: `scripts/check-python-live-list-identity.py`.

A positional call operand can use the same slice core with a validated
literal text receiver and the same literal bounds and step. Both runners
evaluate the operand after the live callee lookup, within the usual
left-to-right argument scan. Successful evaluation delivers the exact
text tag and code points. A reached zero step keeps previous argument
receipts and stops before later operands or invocation. The operand itself
leaves both heaps intact and emits zero receipts.

The unchanged `slice1.py` completes all seven equality-helper calls in
both stock helper placements. Each emits one successful `None` receipt.
Ordinary and empty seeded execution reach the first missing helper with
no user bindings or receipts. Live slice receivers in call operands,
slice assignment and composition remain outside this profile. Live text
receivers in a slice equality guard use the existing guard rule.

A message-free assertion can use `bool()` or `bool(scalar)` on the left
of a single `is` or `is not` link. The checker certifies the optional
positional operand in the shared scalar profile and the right operand in
the singleton profile. Seeded execution reads the live module-first
`bool` binding before preparing the argument. The existing
`legacyBoolIsinstanceSeed` supplies the exact stock type in both
placements. A noncallable mask fails after argument preparation. The
ordinary runner uses its explicit namespace and the same error order.

The stock descriptor uses scalar truth and returns an exact Boolean.
The receipt records that value before the right operand is evaluated.
The identity test uses the existing singleton rule. A failure retains
the caller bindings and both heaps, and skips the tail. Run the exact
CPython 3.13.5 pin and controls with
`python3.13 -I scripts/check-python-bool-identity.py --upstream /path/to/pinned/rigorous`.

A message-free module assertion can compare a stock `list` construction
with an exact flat list literal on either side of equality. The call
accepts zero arguments or one positional flat list or tuple literal.
The checker preserves the scalar tags and order of all elements, and
requires a module global reference for the constructor. The independent
`legacyListSeed` supplies the stock descriptor in both harness placements.

The seeded runner evaluates the operands in source order. It looks up
`list` before allocating a list argument and tests callability after
preparing that argument. A stock call appends a fresh object to the list
allocation table even when the result is empty or matches a prior list.
The receipt records its address and contents. The comparison uses the
closed sequence equality above. The table records reached allocations,
including temporary lists, and keeps the closure-cell heap separate.
An error retains the reached table and skips the tail. In the fixed
ordinary namespace this assertion stops at the missing constructor name
or a noncallable mask with the same reached cell heap.

Run the unchanged pin and CPython 3.13.5 identity and error-order controls
with `python3.13 -I scripts/check-python-list-construction.py --upstream /path/to/pinned/rigorous`.

A checked tuple equality assertion can contain bound `__add__` on an
exact flat tuple literal or unbound `tuple.__add__` with two such positional
literals. The other operands are exact flat tuple literals or the addition
of two such literals. Every link must be equality and the checker validates the
whole chain. The runner evaluates reached operands from left to right
and carries the middle object into the next link. A false link or error
ends evaluation before the next operand.

The unbound path resolves the live module-first `tuple` binding and its
exact stock descriptor before preparing arguments. The separate
`legacyTupleSeed` supplies this type. The runners raise the defined missing
name and stop outside the profile for other bindings. The tuple evaluator
records the absent method on a `None` mask before preparing arguments.
The typed dispatch model returns the nonempty input when adding an
empty tuple, uses the empty singleton for two empty operands, and records
a fresh result for two nonempty inputs. Direct `__eq__` on an exact tuple
with a list returns `NotImplemented`, while operator equality returns
false. The source checker admits the exact `__add__` calls as tuple
operands. The evaluator's literal representatives and reached operands
are local to the assertion, and its equality compares scalar contents. The
existing caller namespaces, closure heap, list heap and generic call
receipts keep their separate observation rules.

The same assertion accepts `tuple()` and `tuple((...))` with one exact
flat scalar literal. The constructor resolves the live `tuple` binding
before preparing its argument. A missing binding raises `NameError`. A
modeled noncallable mask raises `TypeError` after argument preparation.
The stock descriptor delivers the canonical empty tuple or the exact
prepared object and reached tuple heap. The result keeps the argument's
address and incurs no second allocation. These addresses belong to the
assertion. The module binding path tracks addresses for nonempty displays
with live item reads in the shared closure heap.

A reached module name can also supply a comparison operand or the sole
positional operand of stock `tuple`. The constructor reads its callee before
its argument. A missing operand takes precedence over dispatch of a present
mask. A stock call on a known noniterable scalar raises TypeError. For exact
flat tuples the chain carries the live scalar contents directly, with no
projected object address or allocation. These assertions retain the ordinary
and seeded tuple-chain receipt convention. `testtuples11.py` completes when
stock `tuple` is supplied and reaches the defined missing-name error when it
is absent.

Run the unchanged pin and CPython 3.13.5 dispatch and sequencing controls
with `python3.13 -I scripts/check-python-tuple-chain.py --upstream /path/to/pinned/rigorous`.

A named module call can take a single positional tuple identity test, with
one `is` or `is not` link. Its operands are live global reads or the
canonical empty tuple. The runner resolves the callee, reads both operands
from left to right, and delivers an exact Boolean before invoking the saved
callee. Allocated descriptors must resolve in the reached closure heap.
Stock `tuple(existing)` and module aliases retain the original descriptor,
so two tracked tuples with the same contents can still have distinct
identities. Two reads of the same live tuple binding also establish identity.
A module with a checked tuple identity operand retains an origin witness
when binding a closed nonempty display. The witness occupies a slot in the
same closure heap and follows the descriptor through assignment and stock
`tuple(existing)`. Equal witnesses prove positive identity. Different
closed origins leave both identity operators undefined in this profile,
since CPython can share a constant across literal sites. A fresh runtime
allocation at a different address is distinct from a saved constant.
An origin witness always describes a nonempty tuple, so it is also
distinct from the canonical empty tuple.

The opt-in `legacyTupleIdentitySeed` supplies the stock `___assertTrue`
helper. For a Boolean argument, the helper's receipt records `None` on success
and `AssertionError(False)` on a false result. A failed callee or operand read
preserves the reached heaps and prior receipts. The exact four-statement
prefix of `tuple-constructors.py` completes with the stock constructor and
helper, including the positive identity on line 5. The tuple-chain regression
checks the retained descriptor, exact helper receipts, rebound aliases,
independent equal-content closed origins, and the canonical empty case.


A checked stock `tuple` call can consume a new closed flat list
display, either as a direct module call or as the first positional
argument of a named module call. Each element is an exact integer or
Boolean literal, or the singleton `None`. The constructor resolves the callee before it allocates
the display. A present noncallable mask retains that allocation and
reports `TypeError` before any later argument is evaluated. A missing
callee leaves the list heap as it was.

Stock conversion reads the freshly allocated list at its address in the
reached list heap. Empty contents return the canonical empty tuple.
Nonempty contents create a fresh tuple in the closure heap with the
same ordered scalar tags. The result is a tuple reference, and separate
nonempty conversions have distinct addresses. This rule reads the fresh
display immediately. The source profile leaves named lists and mutation
out of this conversion. Seeded execution retains the constructor receipt
and both reached heaps if a later operand fails. Ordinary execution
retains any reached list on a mask in its explicit namespace.

A resolved stock `tuple` descriptor also accepts one checked text value.
Empty text returns the canonical empty tuple without allocating. Nonempty
text creates a fresh tuple in the closure heap with one singleton text
value for each stored Python code point, in order. The checked carrier
covers U+0000 through U+10FFFF, including lone surrogates represented by
escapes in Python source. The source adapter passes code points from the
decoded Python AST. This conversion does not decode bytes, normalize
text, or segment grapheme clusters.

Checked flat tuple displays and the equality helper accept these text
elements alongside the existing scalar tags. Text elements compare by
code-point sequence, and text and scalar elements compare unequal.
The literal's source site provides no separate identity evidence. When
a later argument fails, seeded execution preserves the conversion's
reached heap and receipt, with no outer helper receipt.

The unchanged `tuple-constructors.py` completes in both opt-in
`legacyTupleIdentitySeed` placements. It reaches the missing equality
helper in ordinary and empty seeded execution, and the missing stock
`tuple` in the two legacy helper placements that omit it. The
CPython 3.13.5 differential also exercises separate fresh conversions,
constructor aliases, masks, combining marks, a non-BMP point, and
a lone surrogate.

A checked Boolean equality on two literal Booleans can be lowered to
a Boolean positional operand. This includes the canonical Boolean result
of a checked `not` expression, such as `not ()`. A tuple display in a
positional operand delivers an exact tuple. The live seeded
`___assertTrue` descriptor tests the contents' nonemptiness for either
a tuple payload or a tracked tuple reference. A false Boolean retains
`False` as its assertion payload, and a false tuple retains `()`.

The unchanged `tuple-truth.py` sends `True` and then `(42,)` to the
existing stock helper in both `legacyTupleIdentitySeed` placements.
Both calls settle successful `None` receipts. Profiles without the
helper reach its first missing-name lookup. The two statements leave
both modeled heaps intact and add no user bindings.

A direct named call can take one flat list display or its negation as
its sole positional argument. Entries are checked integer, Boolean, and
`None` literals and live names that read those exact scalar values. Callee
lookup comes first. Entries evaluate left to right before the existing list
table allocates the display. A failed entry leaves that table intact. A
noncallable binding reports its error after the argument is prepared.
Negation allocates the display and supplies its Boolean emptiness result.

The stock `___assertTrue` descriptor accepts the existing list carrier. It
tests nonemptiness, and a failed assertion carries the same empty list
descriptor as its argument. A saved helper alias remains callable after
rebinding its original name. An alias of a supplied list retains its
descriptor and incurs no allocation on read. This profile covers direct
operand construction and seeded list values with their reached list tables.
Ordinary linked functions can receive the Boolean negation. Raw list values
remain outside ordinary closure binding.

The two calls in unchanged `test_list_truth.py` complete with the stock
helper in both opt-in placements. Their allocations are ordered as `[]`
and `[42]`. They deliver `True` and `[42]` and settle two `None` receipts.
Without the helper, the first name lookup fails before allocating a list.

A scalar comparison chain has at least two links. Every link uses one of
`==`, `!=`, `<`, `<=`, `>` or `>=` and every operand is an exact
Boolean or integer literal, including unary minus on an integer literal.
The checker validates the whole chain before folding. Each reached right
value becomes the next comparison's left value. The first false comparison
ends the scan. The result uses the same Boolean operand as a folded tuple
comparison, with no runtime lookup, call, or allocation.

Singleton identity has a separate checked chain for `is` and `is not`.
Each operand must produce `None` or an exact Boolean if evaluation succeeds.
This includes Boolean results of admitted scalar comparisons and nested
identity tests. The checker validates every link and operand, including a
suffix that execution will skip. The runners evaluate reached operands
left to right, carry the middle singleton into the next link, and stop at
the first false comparison or operand error. A successful test produces
a Boolean. Integer and text identities are outside this profile.

Reached operands of a checked `and` or `or` are Boolean or signed integer
literals. The source certificate records the first false value for
`and`, the first true value for `or`, or the last value at the end of
the sequence. A deciding operand permits the checker to use a separate
syntax check on the whole dead suffix. That grammar accepts integer,
Boolean and `None` literals, recursive unary and binary expressions, and
nested Boolean expressions with at least two operands. Names, calls,
and constructs introducing scopes are outside the dead-suffix grammar.
The module still runs full source scope analysis. A reached true division
remains an expression-profile rejection. Skipped true division has no
runtime instruction. The emitted result retains its integer or Boolean tag.

A closed `not` or assertion can also test `None` or a flat literal list or
tuple whose elements pass the scalar check. These tests use only falsity
or emptiness and emit no container value.

`None` can also be bound, read and copied as a module value. It has its
own tag and is false in a truth test. Scalar `==` and `!=` evaluate
their operands from left to right. Two `None` values compare equal, and
`None` compares unequal to an integer or Boolean. The integer
projection used by arithmetic and closed numeric chains applies to
integers and Booleans. Reached scalar arithmetic on `None` stops at the
arithmetic profile boundary. Object identity requires separate evidence
about the objects compared.

The regression emits Lean from Python source and verifies the global
access witnesses, action order and the diagnostic for an assertion
message.

The source runner accepts an initial namespace and builds the Core module
entry using the analyzed spelling of each name. Its correspondence law
matches the exact completion, visible trace and residual namespace.
The execution regression compares CPython and Lean on initialized reads,
overwrites, assertion failure, an unbound read and arithmetic failure.
[Runner contract](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Run/Thms.lean)

```sh
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Thms
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Run.Thms
```

## Module-level augmented assignment

The source runner accepts augmented assignment to a bare name in the
module body. It reads the target through the live module and builtin
lookup, saves that value, and prepares the RHS once with the existing
argument evaluator. A successful operation binds the result in the
module. Any RHS writes already reached survive an operand or arithmetic
failure, including writes to the target. Ordinary and Finite execution
share the same body, with the existing projection preserving its event
sequence and reached state.

The numeric profile accepts exact integers for addition, subtraction,
multiplication, true division, floor division, remainder, power, shifts
and bitwise operations. True division uses the checked binary64 result.
Zero divisors and negative shift counts raise their stock exceptions.
Powers require a nonnegative exponent and a conservative 4096-bit
result bound. Shifts accept counts up to 4096. Attribute and indexed
targets, nested augmented statements, matrix multiplication, and mutable
or custom in-place dispatch are outside this profile.

The unchanged `testaugassign1.py` through `testaugassign11.py` family
uses only module bindings and exact integer operands. It needs no
supplemental names. The division fixture checks its result with a
finite decimal literal using the stock numerical equality rules.

Flat exact tuples share this preparation path for `+=` and `*=`.
Concatenation reuses the other operand when either side is empty.
Repetition admits an exact integer or Boolean count on either side of
the tuple. It checks the signed 64-bit index range before the empty
shortcut, returns the canonical empty tuple for nonpositive counts,
and reuses a nonempty tuple for a count of one. Both operators cap
new results at 4096 elements before allocating. New nonempty results
use the existing fresh tuple witness. With an identity observation,
a direct tuple display on the RHS keeps its own witness even if
concatenation reuses it. Nested tuple elements and custom index
protocols remain outside the checked tuple profile.

The unchanged `tuple-add.py` and `tuple-mul.py` complete with the
represented `___assertTrue` helper. The fixed profiles complete the
assignment and reach the missing helper on line 4.

## Stock print lookup and unbound arguments

The supplemental replay can resolve the stock `print` descriptor. The
ordinary and Finite executors resolve the callee before evaluating
arguments from left to right. A defined argument error delivers the
exception with the reached heap in a silent step. Both a missing callee
and an argument failure stop preparation at the reached operand.

Unchanged `unbound-local.py` completes under both represented-helper
placements. The first callback faults on an uninitialized owned cell
before invoking `print`. The second faults on a free read of the
enclosing cell. The linked diagnostic readback takes the failing code
key and uses its source scope to render the CPython exception class and
message. Execution and helper receipts retain their typed slot errors.

Fully prepared stock `print` calls reach a profile fault with the
prepared heap. Stream output, formatting, and keyword handling remain
outside this profile. The four fixed replay namespaces retain their
existing bindings.

## Stock range validation

The supplemental runner binds stock `range`. Direct calls and the
represented `assertRaises` helper share positional validation. Calls
prepare the callee and argument expressions before checking arity.
Index conversion then checks start, stop and step in order, before
rejecting a zero step. Exact integers and Booleans normalize to
unbounded integer parameters. Represented exact types without an
index protocol raise their stock TypeError.

The helper can discard a successful constructor result and raise its
usual assertion. A matching exception records the exact caught payload,
and a mismatched exception propagates. The ordinary and Finite executors
agree on the outcome and reached heap. The unchanged `range-errs.py`
completes with the supplemental binding and pinned helper.

A nested positional `list(range(...))` argument checks live stock `list`
and `range` with closed positional integers. Only this explicit consumer
collects elements and allocates one exact list, with a 64-element profile
limit. It does not publish a range value or truncate an oversized result.
The enclosing callee is saved before its arguments, which run left to right.
The `list` binding is read before `range`, but constructor errors are
reported before invoking the saved `list` target. Captured reads use the
actual frame dictionary without an ambient fallback.

The direct stock constructor returns an immutable heap-backed range value
only after validation succeeds. Stock `iter` on the range creates a new
iterator cell with its own arithmetic position; `iter` on the reached
iterator returns the same handle. Stock `next` and a saved stock `__next__`
wrapper read and update that one cell. A successful read advances it once;
exhaustion leaves the reached position unchanged. A bare range value is
not an iterator. The direct constructor and iterator do not allocate an
element collection, even for bounds wider than machine integers.

A checked linked `for` over a named range value acquires one stock iterator;
over an existing stock iterator it keeps that same handle. The step updates
its reached cell before writing the loop target. Only stock `StopIteration`
selects `else`; `break` or `return` leaves the next position intact. Existing
closed list/text/tuple loop cases and shared list iteration retain their
respective profiles.

For module argument transport, the checked two-positional shape
`callee(range(stop), following)` saves `callee` and `range` before their
operands. The range constructor settles before the read of `following`;
Seeded enters a published two-parameter function through the ordinary binder
when the supplied frame reads and reached operands support that path. An
explicit `list(range(stop))` can also read the stop from a live name using
the existing bounded stock consumer. Captured lookups do not fall back to
ambient stock bindings. Running an arbitrary captured linked callback with
range arguments, list construction from a stored range, iterator class
observations, keyword calls and custom `__index__` remain outside this profile.

In a checked two-argument module call, `iter(range(closed_ints...))` and
`iter([items...])` save the live `iter` before preparing its actual. The
range and cursor remain distinct objects, and a list iterator keeps the
allocated list witness. The explicit bounded `list(range(...))` consumer
can also bind its result directly to a module name. An identity argument
reads both operands in order and compares live iterator cell addresses,
not contents or cursor positions.

### Stock text and dictionary key cursors

`iter` on exact text advances one stored Python code point, including
surrogates. Exact dictionaries and stock key views use an attached cursor
with a receiver, expected size and next position; no key list is collected
at acquisition. Updating an existing key's value does not move the key.
Insertion that changes the size delivers a sticky `RuntimeError` on the
next read. Deletion and nonempty `clear` while a cursor is attached are model
refusals: the compact entry representation does not preserve tombstones.
Successful exhaustion detaches the receiver. Stock `iter` on a reached
cursor returns the same handle, and bound `__next__` shares its state.

The checked module `for i in range(closed_ints...): d[i] = rhs` uses the
linked loop, publishes each reached `i`, then reads the literal or named
RHS before resolving the store target. A failure retains earlier writes
and the reached loop variable. In the explicit `list(d.keys())` actual,
`list` is looked up before evaluating the bound stock `keys` call. Only
that stock consumer materializes the live view, up to 64 keys; exceeding
the bound is a model refusal, not truncation. Arbitrary mapping protocols,
and captured linked callback expansion remain outside that profile.

### Suspended identity generator expressions

The checked module binding `g = (i for i in range(stop))` admits one
synchronous clause, with no filter, and only the read of its private
loop local as the yielded expression. The compiler does not promote that
local into the containing scope. Creation resolves the live stock `range`
constructor and named endpoint and acquires the outer stock iterator before
publishing the generator. It neither advances the iterator nor reads `i`.

The generator has its own heap identity and retains the acquired iterator
handle. The first resume validates reuse of that handle (CPython 3.13's
inner `GET_ITER`); each successful resume advances it once, binds the
private local and saves the suspension after yield. A later resume runs
from that continuation, not from the constructor. Exact exhaustion closes
the generator and releases the handle; a bad heap witness is a model
failure, not `StopIteration`. `iter(g)` does not create a new generator.
The explicit `range` call retains its Seeded receipt; implicit acquisition
and yield steps do not synthesize receipts. Arbitrary element expressions,
filters, multiple clauses, generator functions, `send`, `throw`, and
captured linked generator consumers are outside this profile.

### Suspended generator functions

A separate source guard accepts uncaptured fixed positional parameters and
private local slots, plain `yield` statements and single-local yield-result
assignments, integer updates, checked
empty-list creation and append, flat loops over a live stock `range` binding,
and flat `while` loops of the form `left < right` on checked integer operands.
A call checks and binds the arguments before allocating the
generator identity; it does not execute any part of the body. On `next`, the
heap supplies the suspended frame, including locals, a pending instruction
suffix and, once reached, the live loop cursor. A yield commits the remainder
of the current iteration before returning to the caller. Advancing to the
next item happens only after that remainder finishes. The stock range name
is read when the loop is first reached, not at generator creation. A `while`
frame resumes the exact body suffix, then re-reads the guard operands left to
right. A false guard continues after the loop without entering its body.

Normal completion closes the generator and delivers `StopIteration`. A
reached Python exception also closes it but delivers the original exception;
a model refusal blocks replay without reporting exhaustion. The checked
body requests cannot reenter the generator. For `target = yield value`, the
operand is read before pausing and the target is retained without a store.
The next `next` or stock `__next__` supplies `None` to that local once, before
the retained suffix. No resume value is passed on ordinary completion.

The checked body can invoke the live exact equality helper with supported
operands. An assignment from a global positional call has only an arity-error
route: the interpreter saves the live callee, reads its actuals left to right,
and rejects nonempty arguments to an exact linked nullary declaration without
entering its body. Without that witness the route refuses; ordinary callback
execution is not available here. Captured lexical cells, `send`, `throw`, and
`close` remain outside the profile.

A module assertion can compare `[item for item in source]` against a closed
integer list. The guard admits one synchronous clause with no filter and an
identity element. The source is a reached named iterable or a checked nullary
call to a generator function. Acquisition happens once, before the fresh list
is allocated. The consumer alternates actual iterator advances with in-place
appends; the private target is never written in the enclosing namespace and
neither `iter` nor `next` is looked up. Only exhaustion reaches the right-hand
list display and equality test. A delivered error retains earlier effects;
the 65-advance model budget refuses instead of returning a truncated list.

### Text loops and identity-list helper actuals

The module form `for item in source: receiver.append(item)` acquires its
iterator once. Each successful advance publishes `item` before resolving the
live `receiver.append` and appending to the witnessed list. A text source uses
the stock code-point cursor, not a list of precomputed characters. A reached
cursor alias advances the same object; exhaustion detaches it. Failed receiver
lookup or append retains the reached module target and cursor.

For `___assertEqual(left, [item for item in source])`, the interpreter saves
the live callee and reads `left` before reading `source` or acquiring its
iterator. The same identity-list consumer builds a fresh list with no target
leak or lookup of `iter` or `next`. This call profile allows up to 128 items
and a final exhaustion check. It refuses on cutoff instead of invoking the
helper with a partial argument. Only the exact checked equality helper can
be entered here. If the saved binding is a recognized noncallable value, the
call fails after argument preparation; unknown overrides remain outside the
profile. Captured frame lookups never fall back to the ambient stock table.

## Explicit stock super argument errors

The supplemental runner can bind stock `super`. The ordinary and Finite
executors use the same prepared call and stock class checks. For explicit
positional calls the profile checks excess arity, a represented non-type
first argument, and a mismatch between a represented stock type and a stock
second argument. The two-argument form considers both subclass and instance
matching. The errors preserve the reached heap and use the stock TypeError
payload, including the distinction between a class and an instance.

The unchanged `testsuper2.py` catches both errors and reaches its final
assertion with `x == 5`. Successful super objects, implicit frame lookup,
keyword calls and custom `__class__` behavior are outside this profile.

## Explicit-globals stock `exec`

The seeded module runner can pass an explicitly supplied, already allocated
frame builtins dictionary to stock `exec` via `runWithFrameBuiltins`. The
call carries the same handle through argument evaluation and heap updates
independently of the module's mutable `__builtins__` entry. The native
inserts that reference into an explicit globals dictionary only when its
own builtins entry is absent. An existing `None` or represented dictionary
takes precedence. The insertion happens before checking the source.

The parser checks the whole ASCII suite before executing any assignment or
class declaration. It accepts blank lines, `pass`, unindented single-name
assignments from decimals or names, one-line `class Name: pass` declarations,
and assertions comparing a linked class's `__module__` with a simple quoted
ASCII string. Class declarations read the stock builder from the captured
fallback and use `Class.build`. The implicit module name uses the explicit
globals dictionary first and then its fallback. A declaration allocates one
class and publishes its reference in the same dictionary in statement order.
Indexed reads return that live class reference. Defined errors and profile
faults retain the reached heap, including previous publications and builtin
insertion. Ordinary and Finite agree on the native result and heap.

The supplemental replay supplies a live represented builtin dictionary
with the stock class builder and builtin module name. It completes unchanged
`testclasses4.py`. Cross-frame builtin capture for arbitrary function
invocations, general class suites and assertions, custom builtin mappings
and class builders, and general operations on class-valued dictionaries
remain outside the profile.

## Function bindings and calls

The function plan keeps the source order of top-level assignments,
definitions and calls. A definition carries its analyzed child path,
fixed positional destinations and lowered body. Each call reads the
function by its module name and supplies ordered positional operands. The
result can be assigned to a name, discarded or tested by a message-free
assertion.

An implicit or declared global read in a function body retains its module
name. This supplies lookup in the namespace at call time, including writes
between a definition and call. Local references continue to use bounded
frame slots. The regression verifies both kinds of lookup.

An ordinary function body can assign a declared global name from a checked
operand. The scope witness selects the module namespace before execution.
The executor evaluates the RHS, then records the module write without
allocating a cell or changing frame slots. Later reads, nested calls and
returned closures use the same module binding, with the original builtin
namespace as fallback. The ordinary and Finite transition and prefix
theorems carry the same writes. Module delivery applies the reached writes
on success, Python exceptions, and profile faults. It publishes a
successful call's result binding after the writes from its body.

The unchanged `testfuncfinally1.py` completes in all fixed profiles. Its
module handler and cleanup use the binding reached by the function call.
The unchanged `nesting-plus-free-ref-to-global.py` completes in both legacy
helper placements and stops at the missing `___assertEqual` in ordinary and
empty-seeded profiles after the two factory writes. Function-local try
writes, global deletion, and cross-module function namespaces remain
outside this slice.

A dictionary display assigned to a module name can use checked expressions,
including calls, for its keys and values. Each key is evaluated before its
value, and the next entry uses the state reached by both. Construction
checks the prepared keys after the last expression succeeds. It uses the
stock ordered insertion rule, which preserves the first equal key and its
position while replacing its value. A failing expression or hashability
check retains prior effects and leaves the assignment's destination
unpublished. Computed displays cover up to fifteen explicit pairs of stock
atoms. Larger computed displays can interleave insertion with expression
evaluation in CPython 3.13.5. Dictionary unpacking and general hash or
equality dispatch remain outside this profile.

The pinned equality helper compares live keys or items views with exact
sets using the same set member equality in either operand order. It reads
the view after both operands have been evaluated and retains the original
operand handles on mismatch. The unchanged `dict-keys-effects.py` completes
in both legacy helper placements. The ordinary and empty-seeded profiles
construct its dictionary and then reach the missing `___assertEqual`.
Run the differential with
`python3.13 -I scripts/check-python-declared-global-writes.py --upstream /path/to/pinned/rigorous`.
[Function plan](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Thms.lean)

```sh
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Thms
```

The module function runner links the selected bodies and publishes them in
the shared Core namespace, in source order. A positional call reads its
callable and its literal or name arguments through that namespace.
Positional arguments at a module call site may also be direct named calls
with literal or name operands. The ordinary runner saves the outer
callable in a frame local, evaluates each argument once from left to right
into separate locals, then invokes the saved callable. The result updates
the selected binding only on successful completion. The runner gives the
labelled invocation trace and a residual state that can be resumed with
further fuel. Its prefix composition theorem agrees with
a run using the combined fuel.

Inside a checked ordinary function, a named call used as a statement may
supply linked positional operands. The executor reads the live callee
first, prepares arguments once from left to right, and discards the return
value before continuing the body. Errors propagate with the reached heap.
The seeded runner uses the same body executor for a published function
invoked through its existing selector. The metadata collectors follow
callee and argument emission order for their checked operand subset.

A supplemental seed can supply the exact stock `object` class. The
callee is resolved from the live namespace. A zero-argument call allocates
a fresh witness in the closure heap, and copying the instance retains the
same reference. For a name receiver in a linked ordinary function,
`receiver.__class__` reads the current value and returns the stock class
when the reached heap verifies that reference. This ordinary operand
also runs through the Finite executor and through the seeded runner's
existing published-call path. Other receivers are outside this attribute
profile.

The existing seeded equality helper can be resolved inside a linked
function. Its projected callable reads from the live module-first
namespace and uses the ordinary executor's argument preparation.
The same checked equality rule covers exact integers and the exact stock
`object` class pair. An integer mismatch retains the ordered pair in the
assertion payload. The enclosing published call settles its own receipt.
Fixed seed entries are unchanged.

A linked positional argument can prepare a call through a live name.
The executor saves the outer callee before visiting its operands. Each
prepared call saves its own callee, then evaluates named arguments, text
literals, and nullary named calls from left to right. The exact stock
`object()` call allocates a fresh instance on the shared heap. Each later
operand and the enclosing dispatch receive that heap, including when a
read, profile check, or call fails. Native calls used as operands do not
publish separate receipts. The ordinary and Finite executions agree on
each step, including the reached heap. A supplemental `type` descriptor
returns the stock `object` class for a live exact instance and can be
resolved through an alias. Operand calls that require entering a Python
frame are outside this profile.

Linked `left != right` for two names reads the operands left to right.
After both reads succeed, the executor checks that the reached heap contains
both exact stock-object witnesses and compares their references. The same
witness yields false and distinct allocations yield true. Other operand
pairs are outside this comparison profile.

The linked pinned `___assertTrue` descriptor accepts an exact Boolean.
False raises an assertion with the Boolean as its payload. The descriptor
is resolved from the live namespace, so a saved helper remains usable
after its original binding is shadowed. With supplemental stock `object`
and `type` and either pinned equality and truth helper placement, the
byte-exact `test_object_class.py` prefix through line 8 completes.
The linked pinned `___assertFalse` descriptor uses the same checked Boolean
rule with the opposite expected value. A true operand raises with the
Boolean payload `True`. A supplemental stock `hasattr` descriptor validates
the exact object's reference in the reached heap. It recognizes
`__class__`, the absent `__dict__`, and missing text names that lack the
double-underscore prefix. Other double-underscore names and nonstock
receivers with text names are outside the profile. An exact integer attribute name raises a type error
after argument preparation and before any receiver query.

With stock `hasattr` and the pinned false helper also supplied, the prefix
through line 9 completes in both runners and CPython 3.13.5.

A linked `try` with handlers and optional `else` supports bounded
same-frame suites of slot writes, checked attribute stores, assertions,
passes, and bare raises. Each successful write updates the current frame or its
heap cell before the next action. A Python error selects a handler using
that reached environment. A selected suite receives the saved error
for bare re-raise, and its completion leaves the handler list. Normal
protected completion enters `else` directly. Profile failures bypass
handler selection.

Named filters and flat tuple displays of names read the live slots or
globals. Tuple construction reads names left to right before validating
the members as stock exception classes. Ancestry matching begins after
validation of the entire tuple. Filter errors replace the pending
completion with the reached frame and heap preserved. Both heap
presentations use this transfer, with a projection theorem relating
their completions and reached environments.

Attribute assignment first evaluates its RHS through the linked operand
path, then reads the named receiver. A live exact stock object and a
checked missing attribute produce the stock `AttributeError` text
with the heap reached by operand evaluation. The payload carries the
exception class and message. Exception attributes such as `name` and `obj`, nonstock
receivers, and descriptor writes are outside this profile. A message-bearing
assertion evaluates the message only if its condition is false. Exact text
becomes the single `AssertionError` argument. A reached message evaluation
error propagates as the completion.

A protected suite may begin with one discarded nullary call to a named
callee. It uses the same live dispatcher as a call outside `try`; class
identity, allocation and initializer routing are unchanged. The saved
boundary receives either a successful result, after which the remaining
protected statements run, or a Python exception, which skips those
statements and resolves the filters in the reached heap. A machine fault
or a fuel cutoff cannot be caught. The call boundary is included in
Ordinary/Finite step and prefix correspondence. Other calls inside the
suites, handler targets, nested try, cleanup, and exception chaining
remain outside the profile.

`python3.13 -IB scripts/check-python-protected-call.py <corpus> <output>`
checks the unchanged `testclasses6.py` helper through line 5 and positive
and negative calls using the exact helper. The default compiler requires
an explicit import profile through line 7 and through the first call on
line 9. With the checked stock `types` profile below, the first call reaches
the helper and catches the generator class's native instantiation error in
Ordinary. The Seeded runner permits the one-argument discarded call only
for a live same-run function whose checked code starts with this boundary;
it still refuses the fixture's native calls.

### Bounded parallel assignment in linked functions

A single flat tuple target of names can unpack a private tuple display of
up to eight integer, Boolean or `None` literals or name reads into up to
eight destinations. The
compiler resolves each destination to its fast-local slot, owned/captured
cell, or declared module global. Implicit globals are not destinations.

The executor reads the RHS left to right before checking arity or performing
any target write. It then writes left to right, including repeated names.
Saved values keep their object identities; the private tuple display does
not leave an escaping object. A missing RHS name takes precedence over an
arity error. Neither error partially assigns a target, and enclosing cleanup
still sees the reached frame. The same transition and reached-state
projection apply in Ordinary and Finite, including calls entered by Seeded.
A materialized iterable, nested or starred target, list target, and attribute
or item store are outside this linked profile.

### Linked flat list displays and stock append

A linked expression can display up to eight closed scalar literals in a flat
list. Each evaluation allocates a fresh list, including `[]`. Assigning the
result uses the existing lexical destination; rebinding a parameter does not
replace the caller's object. No dynamic or nested display is admitted here.

A discarded `name.append(arg)` statement takes one positional name read or
closed scalar literal. The executor resolves and checks the reached stock
list receiver before reading the argument. It then uses the stock append
transition to update the same heap address in Ordinary and Finite. A missing
argument leaves that address unchanged, earlier mutations remain visible
through aliases, and cleanup sees the reached state. Non-stock dispatch is a
model refusal; no synthetic `AttributeError` substitutes for it. These rules
do not grant suspension or change which live objects a `for` cursor accepts.

Module assertions of the form `assert type(name) != name` separately require
the reached stock `type` callee and a stock class on the right. The ordinary
argument read precedes invocation and the right-hand read follows it. The
checked receiver is a stock value or a live linked instance of a class with
stock metaclass behavior.

### Bounded linked `for` / `else`

Linked functions can iterate exact text (up to 128 code points), flat tuples
(up to eight elements), or a fresh display of up to eight integer literals.
The source is evaluated once, before the first assignment to the loop target.
The target is a resolved closure slot; iteration does not publish it as a
module binding. A live list loaded by name does not qualify for the fresh-list
path: snapshotting that list could miss mutations through aliases.

The same-frame cursor runs `else` only on exhaustion. `continue` advances the
current loop; `break` bypasses its `else`. A return or delivered exception
unwinds through enclosed `finally` suites before reaching the surrounding frame.
A cleanup exit can replace a pending exit. Ordinary and Finite use the same
cursor transition, including its reached heap and its fuel cutoff. Generator
suspension, general iterator dispatch, and `range` iteration are not part of
this checked profile.

Linked `while` requires a checked scalar guard (including the literal `1`) and
at least one typed break handler owned by that loop. In a linked loop, a single
local/cell assignment `item = next(iterator)` can be
protected by an unbound named handler whose only statement is `break`. The
callee and receiver are lexical reads evaluated in that order; the call uses
existing immediate-dispatch semantics, not general linked calls under a handler.
Only a delivered exception from that assignment reads the live filter. An exact
stock exception class or a tuple of stock exception classes can match. A match
exits the nearest loop after any enclosing cleanup, a mismatch propagates the
original exception, and filter lookup or validation failure replaces it. Handler
selection does not cover later statements. `while` runs `else` on a false
condition, not on a handler's `break`.

### Sole positional collector

A module-level function or assigned lambda may declare one unannotated
`*rest` formal in an ordinary local slot. Its body still goes through the
full linked-body checker. For an ordinary positional call, the live callee and every
argument are evaluated before binding. A marked code row collects up to
16 exact `int`, `bool`, `None`, and checked class references, in source
order, into one fresh tracked tuple, or uses the canonical empty tuple
without allocation. Stock classes retain their exact token; a linked
class must have a matching live heap witness, and the tuple retains its
identity, not a copy of its class namespace. Repeated entries can name
the very same class. Only then does the ordinary binder write the
collector slot and enter the body. Unsupported tuple members or counts
stop at the reached state without creating a tuple, entering the body,
or writing the caller's destination. The Finite dispatcher projects
both packing and frame entry to Ordinary. Fixed prefixes, annotations,
captured collector slots, starred or keyword call operands, and other
members (including instances, functions and nested tuples) are outside
this slice, as are generic operations on class-bearing tuples.

The checked discarded `___assertEqual(f(...), integer)` call can consume
an integer result from a reached same-run single-collector publication
whose body returns an exact integer literal. The inner actuals are up to
three integer literals. Seeded saves the live helper before looking up
`f`, passes the actuals unchanged to the ordinary binder, and uses the
actual returned value, not the body literal from the guard. A missing
captured binding does not fall back to the ambient table. The empty
collector does not allocate a tuple; a nonempty one packs once. Aliasing
or rebinding the module name does not conflate distinct descriptors.
Keyword-only formals, definition-time defaults on other signatures and
mapping collection are not widened by this adapter.

### Immediate lambda equality assertion

A message-free module assertion can compare an immediate lambda call on
its left with a checked scalar operand on its right. The lambda is linked
at its analyzed child index, not published under a synthetic global name.
It has fixed positional formals without defaults or annotations and a
scalar return without nested calls. The checked return can read locals or
live globals and use integer addition and multiplication. Argument and
expected-value operands use the existing scalar, name-read and literal
integer division/modulo preparation.

The executor selects the anonymous descriptor, evaluates actuals in order,
binds in the checked child frame, then restores the caller on the real
return. Only then does it read the expected value and test scalar equality.
An argument or arity failure cannot issue a Seeded receipt; a reached
resumption records the actual return rather than the later comparison.
Captured calls do not fall back to ambient builtins. This does not add
lambda defaults, keyword actuals, messages, captures or callback dispatch.

`scripts/check-python-immediate-lambda.py --corpus /path/to/rigorous`
replays unchanged `original/k-python/programs/testlambda.py` (SHA-256
`1f261da51291d2f44281706d3457d6b85d07b8d685e47c52f617e6c551262693`)
under seven namespaces and compares reached entries and returns separately
from the supplied order and failure controls.

### Checked dual-collector assertion bodies

A module definition with only `*args` and `**kwargs` can run a bounded
linked body of at most four statements: message-free equality assertions
on those slots against flat tuple and dictionary displays, optionally
ending with a literal integer or `None` return. The ordinary body compiler
lowers implicit fallthrough to a `None` return. The collector slots hold
the actual bound values: canonical empty tuple or a packed tail, and a
fresh kwargs dictionary. Dictionary comparison reads live exact objects and
ignores insertion order; the reached RHS display is still constructed.

The module form `assert f(...) is None` resolves the live callee first and
uses ordered actual preparation and the shared collector binder. Failed
preparation or binding does not enter the body or issue a receipt. A body
fault keeps reached allocations and stops later assertions. A successful
resumption records the actual return even if the module assertion fails.
No callbacks, annotated/defaulted collectors, or general body statements
are added to this profile.

`scripts/check-python-dual-collector-body.py --corpus /path/to/rigorous`
checks the unchanged `original/k-python/programs/testfunctions12.py`
(SHA-256 `bd38f2719a6f544c4fb516d912f0b4fab9766444a22ae602d9034f3be37159e8`)
across the seven actual masks, separately from supplied controls.

### Captured nullary call arithmetic

A linked return may add the results of two nullary calls through lexical
capture slots, or subtract an exact integer literal from one such result.
The compiler checks the source calls and the free-variable slots. The
executor uses ordinary call entry and return: the first result is saved
in a continuation, the second callee is read from its live cell only after
the first call returns, and arithmetic uses the exact integer profile.
A callback failure is delivered before arithmetic; unsupported operands
remain a model refusal after both calls, not a Python `TypeError` emitted
by the model. No synthetic local, duplicate evaluation, or new namespace
lookup is introduced.

`scripts/check-python-captured-call-arithmetic.py --corpus /path/to/rigorous`
replays the physical prefixes of unchanged
`original/k-python/programs/testdecorator.py` (SHA-256
`31d427c85ffb4bb9535c05a8c3d880257fa27f40a68cd09fe40671a533fa1012`).
The first four legal prefixes only publish the two factories. Lines 10 and
11 apply both decorators; line 12 additionally calls the returned closure.

### Ordered module decorator phases

One or two name operands or nullary selectors are read in source order and
saved by value. Only then is the checked module target constructed with its
linked code and any admitted trailing integer defaults. The target has no
incoming captures; linked children and returned wrappers may capture real
cells. Applications use the saved values, innermost first, through the
normal frame binder and executor. This does not re-read a decorator after a
mutation or publish a temporary name. The final value need not be callable.
On a failure, only explicit reached source writes survive; the definition
itself performs no store. Ordinary and Finite share phase settlement but
step the calls with their respective executors. Seeded records settled entry
receipts and supports a subsequent checked nullary integer comparison on a
live final function, including with frame-owned builtins.

This is not general decorator dispatch: selector actuals, annotations,
nonliteral defaults, class decorators, and arbitrary callable protocols are
outside the profile. Each phase invocation has at most 128 linked executor
steps. `scripts/check-python-decorated-definition.py --corpus /path/to/rigorous`
separately exercises phase faults, old-binding visibility, selector effects,
exact return transport, and definition-time literal defaults.

### Exact class-object identity in a linked body

A linked `left is right` between names reads both operands in source
order, using their ordinary lexical slots and live global lookup. It
compares only class objects with checked identity keys, not an instance's
`__class__` or the result of an equality method. A lookup fault is
preserved even if the other operand is outside the identity profile; a
successfully read but unsupported pair is a model refusal, not `False`.

This admits the definition-only prefixes of `testclassmethod.py`. They
still fail at the missing decorator in the actual namespace recipes.
`check-python-class-value-identity.py` separately exercises a supplied
linked decorator that calls the exact unpublished target. Its separate
stock `classmethod` observations are CPython-only. That identity rule does not implement explicit `__get__` or class-suite
lookup.

### Explicitly supplied classmethod wrapping

The module decorator phases can apply a supplied stock classmethod value
(`StockBuiltin.classMethod` / `SeededCall.Builtin.classMethod`) to an
already evaluated linked function. No builtins recipe installs this
value, and a name spelling does not select it. A successful application
allocates one fresh wrapper retaining the original function, including
its capture and closure tuple references. This native operation does not
enter the function, create a caller resumption or report a linked call
receipt. A wrong positional count is a `TypeError`; one non-function
argument is a model refusal (CPython can wrap it). Neither allocates a
wrapper or publishes the decorated name. Earlier explicit writes survive.

`check-python-classmethod-wrapper.py` compares supplied source prefixes
and effect controls with CPython 3.13.5.

### Explicit classmethod binding

The module attribute-call path can select `__get__` on a live classmethod
wrapper before evaluating any actual. It saves the wrapper even if an
actual rebinds the receiver name. With one positional actual or an
explicit `None` owner, binding uses the receiver's checked type; a
non-`None` owner wins without inspecting the receiver. The current owner
profile is exact `int`, `float` and `object`. Unsupported owners are
model refusals, whereas `(None, None)` and wrong positional counts
are delivered `TypeError`s. Binding allocates a fresh method retaining
the original linked function and exact selected owner, without entering
that function or issuing a linked receipt.

A named nullary call on the saved method forwards the owner as one
positional value to the ordinary linked binder. A discarded nullary
chain `wrapper.__get__(...)()` uses the same binder: it first saves the
accessor, evaluates its positional operands in order, then calls the
actual returned method from a private caller slot. It does not look up
`wrapper` again. Ordinary and finite execution use the same return and
unwind continuations. Seeded keeps reached operand receipts and records
an outer receipt only for a linked entry that settles. A successful
binding followed by a rejected binder retains the method allocation
but has no outer entry or receipt.

`check-python-classmethod-chain.py` runs the unchanged physical
`testclassmethod.py` prefixes with `classmethod` and `int` supplied;
all three calls enter the original function with `int` as its sole
argument. Constructor-only runs stop at `int` on line 4. In the seven
actual namespaces the file is admitted, but stops at `classmethod`
before any call. No builtins recipe, class suite, or general
computed-callee profile is expanded.

### Read the saved module value of a linked function

A module with a checked `name.__module__` observation retains the module
value at its top-level linked function definitions. The observer supports
binding the exact value, an identity test against `None`, and equality
with a text literal when the saved value is text or `None`. Other rich
comparisons are outside this profile. The observation neither performs
an ordinary `__name__` lookup nor consults the code row.

At construction the globals-only lookup distinguishes an absent key
(`None`) from a present value the value model cannot represent (refusal).
The saved slot identifies the reached function. A mutable value keeps its
original reference and reflects later mutations; rebinding the module
name does not change it. The slot travels with function aliases and real
returns. Decorated definitions take the slot after decorator operands
and the checked literal-default declaration, before the decorator
bodies execute. Effectful default expressions remain outside this profile.
The separate `__code__` membership audit is unchanged.

### Delete one live module name

The checked module statement `del name` removes only the reached module
binding. A builtin of that name cannot make deletion succeed, but remains
visible to a subsequent ordinary name lookup. Checked direct copies of
that name resolve against the reached heap's captured frame dictionary,
not an ambient Seeded fallback. A present value outside the checked
projection refuses at the copy, rather than becoming `None`. A function
constructed after deleting `__name__` saves `None`, whereas previously
saved references are unchanged. The deletion itself allocates nothing
and enters no frame. The statement profile does not include multiple
targets, a protected suite, or deletion of a local slot.

`check-python-function-module.py` exercises metadata alone;
`check-python-delete-module-name.py` checks the unchanged physical
prefixes and whole file of `testfunctions13.py` and contrasts deletion
with both metadata capture and ordinary name lookup.

### Store an ordinary attribute on a returned receiver

The bounded module target `callee(actual).field = source` uses a named
call with one literal or live-name positional operand, an ordinary field
name, and a literal, live-name, or named nullary RHS. It first saves the
actual RHS, then selects the live receiver callee and reads its operand.
The store uses the exact returned object in the reached heap. In
particular the argument and returned receiver need not have the same
identity. The operation uses the existing checked attribute mutation and
retains earlier linked effects even when preparation, binding, the body,
or the store fails. It does not introduce a global result slot. Finite
execution enters the finite frame runner for the prepared mutation.
Seeded resolves module and captured names before using the same-run
linked publication, and issues receipts only after actual entered calls
settle.

`check-python-returned-receiver-store.py` checks all physical prefixes
of `test-assign-field.py`. In the four captured recipes the write is
visible even when the next statement fails to find `___assertEqual`.
The checked field-equality readback resolves its helper before reading
the attribute and does not consult ambient helpers for absent captured
names. The profile does not add general computed targets or descriptors.

### Own namespace of the stock class dictionary view type

A message-free assertion of literal text membership or nonmembership in
`Receiver.__dict__.__class__.__dict__` reads `Receiver` once, from the
reached module/frame namespace. The receiver must be a live linked class
with the default metaclass. The stock `__dict__` descriptor produces a
mapping view with exact type `mappingproxy`; the final membership test
checks that type's **own** namespace, not the receiver's dictionary or
inherited descriptors. This projection does not expose the temporary
mapping views or allocate observable identity. It does not invoke user
hooks. Unchecked receivers or metaclasses refuse, rather than returning a
boolean or simulating an attribute error.

The closed own-key set follows CPython 3.13.5
[`PyDictProxy_Type`](https://github.com/python/cpython/blob/v3.13.5/Objects/descrobject.c).
`check-python-proxy-membership.py` compares the entire set against that
interpreter and replays every physical prefix of `testobject1.py`. Four
actual stock recipes reach the assertion; the other three still stop at
the missing class builder. Independent controls verify live aliases,
negative membership, missing names, and the boundary at custom metaclasses.

### Own names of a stock class

A literal text membership assertion in `Receiver.__dict__` checks a
named live class's own modeled bindings, including its recorded method,
without consulting bases. Either polarity can carry an optional literal
string. The message is delivered unchanged only if the reached predicate
fails; a receiver lookup failure is delivered first. The temporary view
does not escape or allocate observable identity. Custom metaclasses,
slot-producing definitions, and unmodeled generated keys are outside
this projection rather than being reported absent.

`check-python-class-own-membership.py` replays the unchanged physical
prefixes 3–6 of `dict-attribute.py`, including its own-class assertion.

### Own names of an ordinary instance

The same assertion syntax reads a live named instance's own dictionary,
including through an alias, without falling back to class attributes.
A computed receiver is limited to a named nullary linked class call.
After checking ordinary layout and special methods in the live lineage,
the executor allocates the instance and uses its existing initializer
binder and return continuation. Only the successfully returned instance
is passed to membership, with the reached heap. Faults preserve reached
writes and skip membership and the optional literal message. No proxy,
replacement dictionary, helper, or module binding is introduced.

`check-python-initialized-instance-membership.py` checks that boundary
on unchanged prefixes 7–8 of `dict-attribute.py`. Other computed
receivers, native layouts, slots, hooks, custom metaclasses, and
unmodeled descriptors are outside the checked profile.

### Named truth guard with a single raise

`if not name: raise constructor(...)` can check a named module read and
one raise arm with no `else`. Truth is exact for booleans, integers,
floats, text, bytes, functions and live linked classes with the default
metaclass. Instances, custom metaclasses and other unchecked truth tests
still refuse. This includes `None`, which the ordinary namespace bridge
also uses for present opaque values. The true path
never looks up the constructor or its argument. Otherwise the run saves
the live constructor, evaluates the optional literal or named argument,
and settles the checked stock raise payload in that order. This action
itself changes no bindings, allocates nothing and emits no linked entry,
resumption or receipt. It uses the reached frame's globals and builtins.

`check-python-truth-raise.py` checks `types_truthy2.py` at all six physical
prefixes. Four actual captured recipes finish the whole file, retaining
`x` as an instance of the same `C`. The other three still stop at the
missing builder before either truth test. Separately supplied controls
exercise an executed raise and verify that earlier linked writes survive.

### Integer arithmetic on a nullary call actual

A checked argument may add one or two exact integer literals to the
result of a single named nullary call, left-associatively. The existing
call continuation receives the actual return before arithmetic. It does
not call again for the second addition, fold away `+ 0`, or proceed to a
later argument on failure. Ordinary module execution uses its private
result and scratch slots; Seeded observes the current linked publication
through its live namespace, retains reached writes and records a receipt
only for an entered, settled argument call. The outer callable is saved
before the actuals, and only invoked once preparation succeeds.

Other arithmetic types and longer, right-nested or call-valued addends
are outside the profile. A non-integer return can reach a model refusal
*after* a real call; it does not become a modeled Python `TypeError`.
`scripts/check-python-nullary-integer-actual.py --corpus /path/to/rigorous`
compares the unchanged physical `test-add-with-funcs.py` prefixes.

### Direct sole keyword collector

An immediately called module-level `lambda **rest: rest` can bind its
result to a module name or supply the first operand of a checked equality
call with an exact dictionary display. The formal is one ordinary local,
checked in the lambda's own scope; spelling it like a module name does
not capture or overwrite that name. Up to eight distinct explicit keyword
operands admit exact atoms and live name reads. There are no positional
operands, defaults, mapping spreads, or mixed signatures in this route.

The runner saves the live consumer (if present), resolves the linked
lambda, then reads the keyword operands left to right. On success it
packs a fresh ordered dictionary, including for zero keywords, and passes
its reference through the existing frame binder. The ordinary return
supplies that same reference. The equality consumer prepares its separate
right display only after the lambda returns. Neither lookup failures nor
failed keyword preparation allocate a collector or issue an invocation
receipt. A captured caller reads its actual frame dictionary, without an
ambient fallback. Returned aliases keep the same dictionary reference.

### Fixed formals followed by a keyword collector

The module profile also admits a named function with up to four
positional-or-keyword locals followed by an optional `*args` local and one
`**` local, and a direct return of the declared locals as a tuple. It saves only exact integer
literal defaults, in the immutable suffix attached to the definition's
code row. An explicit call selects the live descriptor (including a
retained alias), then reads its actuals in source order. The fixed binder
reports overlaps with positional arguments and missing required formals
before allocating either collector; it rejects excess positionals if there
is no `*args`. Otherwise the checked scalar tail is packed in source order
using the existing positional tuple representation. An empty tail uses the
canonical empty tuple without reserving a cell. The leftover keywords build
a distinct ordered dictionary even when empty. The completed vector enters
through the standard frame binder; the private collector slots are not fixed
formals. The tuple allocated in the body retains the actual collector
references. Indexing validates their live heap witnesses.

A checked indexed equality consumer resolves its live helper first, reads
the reached index, then prepares the expected dictionary or flat tuple.
The tuple comparison validates the reached flat operands and does not
repack the positional collector.

The same call profile accepts `**` sources from the live exact atom
`dict` representation or bounded dictionary displays. The callee is saved
before the actuals. Displays read key then value and use ordinary display
replacement before their heap dictionary is merged. Each spread, and each
following contiguous group of explicit keywords, merges in insertion
order. An overlap stops that merge before any later group; all expressions
in an explicit group are evaluated before checking its overlap. Exact
nonmapping operands fail at their spread. Non-string keys in merged input
are rejected only after all groups have merged, before formal binding.
Positional/keyword collisions and default completion still belong to the
fixed binder. Merge diagnostics use the reached descriptor's declared name
and its recorded publication-time module qualifier (no heap cell is used
for that metadata). Aliases preserve both. The private accumulator doesn't
occupy a Python heap cell; source dictionaries survive failed preparation,
but the collector dictionary and return tuple are allocated only on their
respective success paths. No arbitrary mapping protocol, starred positional
actuals, keyword-only slots, or nonliteral defaults are admitted by this
route.

`python3.13 -IB scripts/check-python-dual-collectors.py --corpus <corpus>`
compares the unchanged `kwarg.py` physical prefixes and separate controls
with CPython 3.13.5.

### Keyword-only formals after a named positional collector

A separate bounded signature admits a leading `*args` and one or two
keyword-only locals, optionally followed by `**kwargs`, with no fixed prefix. Each slot has
its own absent or saved exact-integer literal default; a required slot can
follow a defaulted one. The shared binder consumes already prepared actuals:
all positionals stay in the ordered tail, named actuals fill only matching
slots, and omissions fault before packing or entry. Unmatched keywords
fault without `**kwargs`; otherwise only those unmatched keywords enter a
fresh ordered dictionary, even when empty. The shared `**` actual preparation
still owns merge collisions, operand faults and string-key checks. A failed
bind leaves any already reached source dictionary displays intact and does
not allocate either collector.

The profile returns the declared locals in order as a fresh tuple retaining
the witnessed scalar tail (or the canonical empty tuple). With trailing
`**`, it also retains the original dictionary reference. The checked
indexed consumer resolves the live helper, validates the reached index,
then prepares the expected literal. Without trailing `**`, the bounded
integer nested assertion resolves the live helper before preparing the
inner call; a missing helper cannot cause inner entry or a receipt. This
does not add bare-star, fixed-prefix, or nonliteral-default keyword-only
signatures.

`python3.13 -IB scripts/check-python-keyword-only-remainder.py --corpus <corpus>`
audits the exact `kwonlyargs.py` file and independent controls. The separate
`check-python-keyword-only-formals.py` regression covers the mapping-free
prefixes.

### Bounded local class in a function `try`

A class may lead a checked function `try` suite with at least one handler
and no `finally`. The destination is an ordinary function local, not an
owned cell, a nonlocal or a global. The plain class has no base, one
named base, or one starred name with an exact tuple value, and a
method-free body of up to 32 `pass` or checked scalar/name-read
assignment statements. Its body runs in a fresh namespace. Methods,
decorators, keywords, additional or computed header operands, and general
class body effects are outside this profile. The source adapter
rejects generic class and function declarations rather than erasing
unsupported type parameters.

The builder is looked up before the base; a present noncallable builder
is rejected only after the base read and any expansion. The starred
name is read once at the header position. The existing exact-tuple
expander reads the reached tuple without consuming or replacing it. A
known non-iterable scalar fails before the body with the stock expansion
`TypeError`. Other iterables are not run. The stock builder can construct
with zero or one supported extracted base. The audited singleton class
exports in the prepared `types` profile below, and the exact builtin
`PySlice_Type` when explicitly provisioned, select stock `type`.
Their checked lack of `Py_TPFLAGS_BASETYPE` produces `TypeError: type
'<name>' is not an acceptable base type` in `best_base`, after the body
and before MRO or class allocation. A linked class with the same spelling
cannot supply the witness. Other ineligible classes and mixed vectors
using these tokens are refused. With exactly two bases, the protected
route recognizes only the exact ready, base-eligible `int` and `float`
class tokens with metaclass `type`. It runs the same private body before
comparing their solid roots. In either order, those two incomparable
roots raise `TypeError: multiple bases have instance lay-out conflict`.
A matching root does not imply successful construction: that route
stops before MRO checks. Other tokens, metaclasses, and wider tuples
remain outside this profile. A supported scalar *member* in the single-base
route can instead fail during the metaclass call after the body. A successful
build writes the local and then executes the protected suffix. Failure leaves any old
local binding intact, does not run the suffix or `else`, and passes the
actual defined error to the existing same-frame filter logic. Handler
and else errors are not matched again by the same `try`. A profile fault
bypasses all handlers, preserving the reached heap. Finite projection
covers class allocation, the local write, and delivery or fault.

`python3.13 -IB scripts/check-python-protected-local-class.py <corpus> <output>`
retains the fixed-base regressions. `python3.13 -IB
scripts/check-python-protected-class-star.py <corpus> <output>` checks
exact `testclasses5.py` prefixes against CPython 3.13.5, plus independent
calls and refusals. The unchanged five-line helper definition now links
and completes. The contiguous prefixes through lines 7, 9, and 10 still
require an explicit import profile. With the checked stock `types` profile
below, Ordinary completes the exact prefix through line 15 by catching the
stock singleton ineligible-base errors. With the stock `slice` binding
also supplied, it completes through line 16. In Ordinary, separate calls to that exact helper with no arguments
reach its `AssertionError`, and one supported scalar can reach the caught
metaclass error. An independent singleton linked-class control uses the
same builder as a fixed named base and preserves the original base's
identity. The unchanged helper called separately as `helper(int, float)`
or `helper(float, int)` packs both live class tokens, runs the class
body, catches the exact stock layout error, and does not reach the
protected assertion or publish the class locally. A reached body error
preempts the layout error. The paired controls test the caught path,
exact re-raise, live alias lookup, old local preservation, and refusal
of duplicate/MRO, other layout and other metaclass routes.

### Module class statements

The module-level profile uses the same native class operation for a method-free
body of at most 32 statements (`pass`, literal assignments, or simple name
reads). The same namespace plan admits a flat unpack of up to eight closed
scalar literals into the same number of non-reserved class-local names.
The whole display is checked before any namespace store is emitted. The
private display needs no materialized tuple; stores run in target order,
including repeated targets. Name reads on the RHS of an unpack, arity
mismatch, and nested, starred, or non-name targets remain outside this
profile. The module grammar admits up to three base parts. A part is a
name, a checked scalar literal, or `*` followed by one of those operands
or an exact tuple display of up to three of them. It evaluates each part
once, left to right after resolving the builtin builder. A starred display
is private to the class header; it does not publish a tuple of class values.
A reached starred value can use the checked exact-tuple view. A supported
non-iterable scalar fails immediately, before reading subsequent parts.

Only after expansion does the stock builder examine the bases. The
expanded vector is bounded to three bases; zero or one base keeps the
previous checks. The two- and three-base paths support exact stock
`object`, `int`, and `list`, plain linked object chains, and live pairs
whose direct bases are in that plain profile. The last case re-settles the
parent's layout and C3 from its live earlier bases and checks both against
the stored metadata. It does not admit arbitrarily recursive multi-base
graphs or use a three-base class as a further base. The checked types all
have stock `type` as metaclass; a mix with checked scalar instances fails
metaclass selection before the body.

The body runs before layout or MRO settlement. The builder chooses the
first base on the winning solid-layout path, rejects incomparable native
layouts and duplicate identities, and runs C3 on the parent linearizations
and the ordered direct vector, rejecting a conflict.
Successful construction stores a new class in the module **after** its body
and base settlement. Failure leaves the earlier binding in place. Ordinary
and Seeded run this native body; Finite projects ordered base preparation,
settlement, and the reached class observations.

Checked observations on a reached class include its truth, alias identity,
scalar namespace members, `__doc__ is None`, `__module__`, `__name__`, and
ordered identity assertions for `__bases__` and `__mro__`. Those assertions
do not expose general class tuples or tuple identity. Inherited scalar
lookup follows the checked MRO but stops if it would have to look in a
native `int` or `list` namespace. Instance construction for multi-base
classes is excluded. The whole unchanged `testclasses1.py` runs with
explicit stock seeds: `class C(B, * (int, A))` keeps `(B, int, A)` as its
direct bases, selects `B` for layout, and has MRO `(C, B, int, A, object)`.
Unchanged `testbools8.py` still runs with explicit stock seeds.
`testclasses4.py` keeps its separate bounded `exec` path and obtains
`__module__` from the supplied builtins mapping. Arbitrary iterables, custom
`__mro_entries__`, decorators, class mutation, and general descriptor
access remain excluded.

For a previously checked class name, an assertion of the form
`assert C().field == literal` can use the ordinary nullary call and attribute
read. The name is resolved live, construction (including any admitted
initializer) happens once, then the read uses that returned object, not a
shortcut through the class namespace. A construction fault prevents the
read; a read fault prevents the comparison. This is not a new descriptor or
constructor dispatch profile. Together these paths cover unchanged
`destructuring-bind.py`; namespaces without `__build_class__` still fail at
the class statement.

```sh
python3.13 -IB scripts/check-python-module-class.py /path/to/pinned/rigorous /tmp/module-class.json
python3.13 -IB scripts/check-python-class-literal-unpack.py
```

### A single method in a module class

A class with no base expression, or one named `object` resolved at run
time, can contain one undecorated ordinary method or `__init__`. Scalar
class assignments before and after it still use the reached class
namespace. The linker assigns the method an ordinary code reference;
class construction creates its zero-capture function at the definition
site. Calls use the existing function frame and linked initializer path.
A name read by the method sees the current module globals and builtins,
not the ordinary class namespace. A late class-body failure does not
publish the class, and a scalar assignment can replace a method under
the same non-reserved name.

Only fixed positional parameters without defaults or annotations are
admitted. CPython evaluates defaults from left to right in the class
namespace at definition time, before later class assignments; using the
module lookup there (or evaluating defaults in the eventual method
frame) would be incorrect. This profile rejects those definitions; it
also rejects nested scopes, captures, and references to `__class__` or
`super` that could require an implicit class cell. There is no added
metaclass, `__new__`, or descriptor dispatch.

Unchanged `testclasses9.py` runs with a stock builder and `TypeError`
binding. Its initializer returns an integer; the existing initializer
check raises `TypeError: __init__() should return None, not 'int'`. The
allocated instance and its dictionary survive in the modeled heap,
without publishing the call's destination.

### Passive direct `str` subclasses with an empty payload

A single reached stock `str` base can publish a class with a checked scalar
body, no special names or methods, and exact stock metaclass. Rebinding the
base name is not evidence of this profile. Nullary construction allocates a
fresh linked object and its own dictionary; its native layout represents
immutable empty text, not a bare `str` or an object-shaped base. Truth and
scalar field reads check the object's live owner; writes preserve the owner,
identity and empty payload. A known class scalar can be shadowed on the
instance. Unclassified inherited native members are not reported missing,
and calls with arguments refuse before allocation. Custom constructors,
metaclasses, additional bases and general string operations remain outside
this profile.

This route does not supply `str`. The exact opt-in stock namespace reaches
`testobject2.py`'s class publication, construction and both field readbacks;
the narrower physical-prefix recipes still stop before those operations.

### Direct `int` subclasses returning an exact builtin number

A separate retained-hook route checks the live stock `int` base, the
stock `type` metaclass, and exactly two undecorated fixed-positional
functions, `__new__` and `__init__`, with one to five parameters each.
The existing metaclass route still requires its own fixed arities and
lookup guards. A checked call resolves the original class and unwraps its
owner's own `staticmethod`; the executor prepends that class once to the
reached arguments. It does not allocate an integer-subclass instance.
After a successful exact builtin `int` or finite `float` return, the
original call receives that value without an init lookup: neither value
is an instance of the proper `int` subclass. Finite decimal returns use
the checked binary64 conversion, including the sign of zero. A failed
allocator keeps reached effects and does not publish a construction
result. Ordinary/Finite step and prefix projection includes dispatch,
return settlement and the checked class-identity observation.

Unchanged `testclasses7.py`, `testclasses8.py` and
`koehl/do-not-run-init.py` complete with stock bindings. A class identity
assertion on a plain named receiver or the result of a checked positional
class candidate resolves the live receiver once and checks its exact
class before looking up the right-hand name. It compares class keys, not
numeric equality or a metaclass comparison. The keys cover `object`,
`int`, `float` and live linked classes with the stock metaclass. Other
class observations and general descriptors are not admitted. A return may
have a dead suffix of assertions only, after checking the whole source
scope. Defaults, collectors, general argument binding, native allocation,
and other return types stay outside this slice. The native generator base
and constructor, and the later cell observations in the two fixtures,
remain outside the checked profiles.

`python3.13 -IB scripts/check-python-int-new-return.py <corpus> <output>`
compares the three unchanged pins and success, failure, and refusal
controls against CPython 3.13.5.

### Direct no-hook `type` subclasses

The module path checks a method-free, empty namespace body over the
live stock `type` base, including when that value is reached through an
alias. The resulting class has stock `type` layout, direct base `type`, and
MRO `(result, type, object)`. Class identity and selected metaclass
identity are stored separately. Metadata checks can compare `__class__`,
`__base__`, `__bases__` and `__mro__` without exposing a general tuple of
classes or running descriptor dispatch.

For an object-layout class with zero or one checked base, the optional
single `metaclass=Name` operand is read after the base. The winner is
stock `type` or a live direct child with no methods or custom namespace
entries. A child wins over stock `type` in either order; distinct children
conflict before the body. The heap-backed base chain and its earlier
metaclass links are rechecked. The winner inherits stock namespace
preparation and type construction unchanged: the class body reads the
reached `__name__` and performs only checked scalar assignments, then
layout and MRO settle before allocation and publication. No custom
namespace or hook is substituted with an ordinary dictionary or a no-op.

Unchanged `testclasses2.py` completes with stock bindings. `M` is an
instance of `type`, while `A` and `B` are instances of `M` even though `B`
explicitly requests `type`. This does not admit the hooks in
`testclasses3.py`, deeper `type` ancestry, multiple or starred bases with
explicit metaclass keywords, multi-base inheritance through a selected
child metaclass, class mutation, calls to the resulting metaclass or
classes with a linked metaclass, or the general metaclass protocol.

### Retained hook definitions on a direct `type` subclass

Constructing the metaclass and using it are distinct. A module class over
one live stock `type` name can define a single undecorated `__prepare__`
with two fixed formals and an optional final `**kwargs` formal. The method
has a checked ordinary code row, zero captures, no annotations or defaults,
and no implicit class cell. The compiler retains the keyword-dict formal
without installing any argument binder for that hook. The function code
retains module-global reads, not values copied from the class namespace.
Checked scalar class writes can precede or follow the definition; the class
is allocated and published only after the body and layout settle.

A live retained method is not a passive metaclass. Selecting it for a
class, using it as a deeper `type` base, or calling the resulting
metaclass remains unsupported. The method is not exposed as a general
callable or descriptor, and neither its body nor stock `__prepare__`
is run in its place.

The class plan can also retain an ordered set of up to three distinct,
undecorated `__prepare__`, `__new__` and `__init__` definitions, with
checked scalar writes between them. Each is linked at its definition
site without executing its body, with the same restrictions on captures,
defaults and annotations. Only a live stock `type` base enables this
plan. After the body, the retained `__new__` is installed as a private
staticmethod wrapper around the raw function. The wrapper's identity is
indexed by the owning class and is not the raw function's identity.
`__prepare__` and `__init__` remain ordinary function bindings. No
partially constructed class or wrapper is published on a failed body.

Name-to-name body equality can compare two live linked classes only under
stock `type` metaclasses; it does not dispatch custom equality.

#### Explicit stock `type.__new__`

A linked body can return `receiver.__new__(cls, name, bases, namespace)`
with four positional name operands. Only an exact live stock `type`
receiver supplies the checked builtin wrapper. Resolve the receiver
before reading the four operands in order. The wrapper checks the explicit
subtype before parsing the remaining three arguments. A validated direct
`type` subclass without scalar class attributes can be used as that
subtype, even if it retains `__new__` or `__init__`. The result records
that exact metaclass identity. This is not `type(...)` or metaclass
selection through `__build_class__`: no custom `__new__` or `__init__` is
called, and the wrapper does not escape as a value.

This slice consumes an already-reached exact scalar dictionary with an
explicit text `__module__` and ordinary text keys. It copies the checked
fields and leaves the input dictionary unchanged. The empty base tuple
uses `object`, with settlement through the checked stock layout/C3 path.
Custom base metaclasses, general tuples of classes, missing module lookup,
reserved keys other than `__module__`, descriptors and broader attribute
lookup or call binding remain outside this profile.

The hash-verified `testclasses3.py` prefix retains the explicit return
on line 16 and all three definitions through line 24. The full fixture
still rejects at `class C(metaclass=M2, x=5)`.

#### Body phase on a reached prepared dictionary

`PreparedClass.check?` checks the body of a located, direct module-level
class with no decorators or base operands. `source_ast.py` supplies the
actual declaration line, and the declaration name is the qualname in
this profile. Only `pass` and at most 32 scalar assignments are supported;
there are no methods, cells, computed expressions or annotations. This
phase does not evaluate header keywords or acquire a namespace.

Given an already reached exact dictionary, the body reads `__name__`
from it before consulting globals. It writes `__module__`, `__qualname__`
and `__firstlineno__` before the body, and `__static_attributes__ = ()`
only after normal completion. It writes into the same dictionary, keeping
key order on replacement and retaining reached writes on failure. The
empty stock tuple can coexist with checked scalar subscript writes on this
namespace. Reference-bearing exec dictionaries and general mappings are
outside the profile.

The explicit stock `type.__new__` path accepts this metadata-bearing
namespace with empty bases. The checked copy retains `__firstlineno__`
and the empty tuple, moves `__qualname__` to separate class metadata,
and leaves the original ordered dictionary unchanged and live. This is
not a mapping-proxy API or a model of all type-generated attributes.
No destination is published by either phase.

#### Ordered header and live ordinary `__prepare__`

`PreparedClass.checkHeader?` separately checks an undecorated, empty-base
module class header with a required explicit `metaclass` and up to eight
unique explicit keywords. Operands are reached names, scalar literals or
existing checked stock nullary calls. No starred bases, `**` expansion,
arbitrary header calls or other builder implementations are admitted.
With the stock builder, all values are read once in source order before
selection and binding. A missing builder fails before those reads.

The selected class must be a live direct stock-`type` subclass with a
retained ordinary `__prepare__` row in the ordered-hook representation.
In this case CPython finds the function on that class and returns it
unbound: the call receives the class name and the empty bases tuple,
not an implicit `cls`. The binder excludes `metaclass` from the forwarded
entries, checks collisions with positional-or-keyword formals, and
installs a fresh ordered scalar dictionary for a `**kwargs` formal.
Positional-only names can appear in that dictionary. A function without
a collector is checked only with no forwarded keywords. The original
forwarded entries are not modified when the hook changes its collector.

`ClassPrepare.run` enters the retained row with the ordinary executor and
returns the **same** reached exact dictionary after validation, including
aliases or a returned keyword dictionary. Failures preserve reached
argument and body effects. Bound descriptors, inherited/default prepare,
the earlier single-method retention profile and broader mapping results
are not supported by this phase. It runs no class body and publishes no
destination. The matching finite run projects to the same event log,
result and reached state.

`python3.13 -IB scripts/check-python-class-prepare.py <corpus> <output>`
compares this phase with stock CPython 3.13.5 on the hash-verified prefix
through line 26 and focused controls.

#### Live custom `__new__` up to its return

After the empty-base class body succeeds, `ClassNew.run` takes the saved
selection, class name, original ordered forwarded keywords and the same
live namespace dictionary. It revalidates the selected direct stock-`type`
subclass against the reached heap; a global rebind cannot change the
selection, and stale or shadowed class metadata is refused. The admitted
slot is the owner's retained `staticmethod` wrapping the original
ordinary function. The descriptor gives no bound receiver; the stock
allocation slot itself prepends the selected metaclass once. Name, empty
bases and the namespace follow. As for prepare, the checked binder
handles fixed positions, positional-only names, collisions, and a fresh
scalar keyword collector where declared. The ordinary executor enters
the resulting function, whose explicit `type.__new__` expression, if
reached, uses the separate checked stock operation. The original
namespace is neither substituted nor copied by the slot; stock
`type.__new__` still copies it when it constructs the class.

The boundary preserves the hook result and reached state. It recognizes
a live class with the exact selected metaclass as eligible for init, and a
known stock scalar as foreign. Other result types are returned with
unchecked init routing. No init, fallback lookup, arbitrary descriptor
replacement, or publication is performed, even for a foreign return.
`runClassNew_project` relates the finite and ordinary runs including
failures, returned values and event logs.

`check-python-prepared-class.py` stages the byte-exact fixture prefix
through live prepare, body and live custom new. The returned class needs
init; it does not yet have `c`. `check-python-class-new.py` checks focused
slot, failure, alias and refusal controls.

#### Returned-object `__init__`

`ClassInit.run` takes a successful allocation return and the saved
class-call operands. Known foreign stock scalars skip init without any
lookup or collector allocation. For a live class with the exact selected
metaclass, it checks that actual metaclass's own retained ordinary
`__init__`. This is special-method lookup: it does not read
`returned.__init__` through ordinary class attribute lookup, or use the
current global binding of the metaclass name. Binding supplies the
returned class itself once, the original name and empty bases, the same
prepared dictionary, and an independent collector from the original
ordered keywords where declared. Inherited/fallback init and broader
return routes are refused.

The normal call machine runs the function. `None` leaves the original
allocation result unchanged; a known non-`None` type gives CPython's
initializer return error. Earlier body errors take priority and reached
writes survive. There is no destination to publish. The full finite run,
including its result or fault state and event log, projects by
`runClassInit_project`.

#### Bounded class-owned scalar attributes

The existing attribute-store machine evaluates the RHS before reading
its receiver. A checked class store then changes one live heap cell at
the returned class's existing identity. Saved references compare stable
creation metadata and resolve the current class-owned writes from that
cell. The prepared dictionary is not that cell: subsequent writes to it
and to the class-owned copy are independent. Replacing an owned entry
keeps its position; a new entry appends. There is no public type-dict
mapping proxy. `Class.storeOwnedAttribute_spec` proves that a successful
store keeps the original alias live, does not allocate, and preserves
every other cell. The store and read use the existing ordinary/finite
mutation and operand correspondence.

Admit at most 32 distinct written scalar fields on a metadata-bearing
copy with exact `object` layout and ancestry, no class methods or hooks,
and an actual live direct stock-`type` subclass metaclass with no extra
members beyond the retained hooks. This excludes custom setattr, data
descriptors, user bases, native layouts, non-scalar writes, slot names
and `mro`. The check does not pretend to implement inherited lookup or
shadowing for user bases. Reached writes survive a later failed
assertion or an unsupported operation.

`check-python-class-init.py` stages the hash-verified fixture through live
prepare, body, new and **successful** init. It reaches `self.c = 3` and
the following keyword assertion, and reads `c == 3` through the saved
returned-class reference. The Lean test deliberately does not assign
`C` or run the source `assert C.c == 3` as a module statement. The separate
module-entry differential below checks that publication and assertion.

#### Bounded module-entry publication

The composed route checks an undecorated, empty-base class with an
explicit `metaclass`, at least one forwarded named keyword, and a located
prepared body. It does not retry the older singleton-metaclass route on
failure. `ClassStatement.runWith` evaluates the header once, enters live
prepare, runs the body on the exact returned dictionary, enters live new,
and uses the returned object's checked init route. Each hook has a
1,024-step budget; a fault or exhaustion is not a Python exception. The
Ordinary and Finite constructions agree on the returned value or stop,
reached heap and hook events (`runClassStatement_project`).

Both module runners replay reached global writes before publication. Only
success binds the actual result to the original destination. Failure adds
no binding of its own, even if the hooks changed that destination or
escaped references to the class and the original dictionary. With frame
builtins, Seeded reads `__build_class__` from the captured dictionary; it
does not fall back to a different builder. This route does not extend the
existing layout, namespace, binding, attribute or slot profiles.

`python3.13 -IB scripts/check-python-composed-class.py <corpus> <output>`
compares Ordinary and Seeded with CPython 3.13.5 on unchanged, hash-checked
`testclasses3.py` through `assert C.c == 3`, plus controls for phase order,
failure, reached writes, escaped identities and refusal. The stock
builder must be present; admission alone is not normal completion.

The body reuses the checked stock operands. Equality against a flat
`tuple` display reads the left name, then evaluates the display's items
in order, then compares the reached exact tuples. A text-key item test
reads the receiver and performs checked subscription before comparing
its result to the integer literal. The text-key absence test requires a
live exact dictionary, not a general mapping. False assertions stop the
body; a missing key is a `KeyError`, not a false comparison. A return of
a checked scalar dictionary display allocates a fresh dictionary only
when reached. These rules do not bind keyword arguments or call a hook;
internal tests supply already-bound ordinary frames to the linked code.

### Checked three-argument stock `type`

A module can evaluate `type(name, bases, namespace)` as a discarded call,
store its result in a simple name, or pass it to the seeded
`___assertRaises(expected, type, name, bases, namespace)` helper. The
callee and arguments are reached in source order. Names and scalar
literals are allowed; a final dictionary display allocates only after the
preceding reads succeed. A bases tuple display is private to the call; it
does not expose a general tuple of class objects. A reached exact scalar
tuple can also supply bases. The live callable must be the exact stock
identity (or, at the outer helper site, the checked helper); a syntactic
name is not a builtin binding. One-argument `type` queries retain their
separate path.

The constructor accepts at most three checked bases, defaults empty bases
to `object`, and uses the stock metaclass selection, layout and C3 checks
above. It validates the name after layout selection but before duplicate
and C3 checks. The live namespace must be empty or contain just an explicit
text `__module__`. An empty namespace suffices to report the checked
constructor errors, but successful creation requires explicit `__module__`:
CPython's implicit lookup uses the module dictionary, **not** the combined
globals/builtins lookup used for ordinary operand reads. No class is
published on failure. Argument allocations survive, and a class built
successfully before a helper raises `AssertionError` is retained in the
modeled heap, without a module binding. Custom metaclasses, entry hooks,
other namespaces, surrogate names, and unsupported ancestry stay outside
the checked profile rather than becoming Python exceptions.

This completes the unchanged `test_mro_disagreement_type.py` under the
explicit stock recipes with the legacy assertion helper. The final C3
error reports the blocked heads `HorizontalGrid, VerticalGrid`, not the
direct input `HVGrid, VHGrid`. The four fixed recipes still lack the
class builder. The differential also runs each constructor error uncaught
so the exact class and message are checked independently of the helper.

```sh
python3.13 -IB scripts/check-python-stock-type.py /path/to/pinned/rigorous /tmp/stock-type.json
```

### Linked classes inside functions

A linked class statement resolves the builtin `__build_class__` slot
before evaluating the optional base and tests a present callable after
base evaluation. The base uses the enclosing
function's reads and checked operand preparation. The ordinary stock
builder admits no explicit base, the exact stock `object` class, or a
validated linked class. The supported scalar non-type bases run the body
before their metaclass call reports the exact type error. Allocations
from the base expression survive subsequent errors.

The class body starts with the implicit `__name__` read for `__module__`.
It runs passes and scalar or text assignments in its own namespace. It
can define one undecorated fixed-positional method among those statements.
An analyzed class-name read checks the reached namespace before globals
and builtins. An analyzed free read checks the namespace before the live
enclosing cell. The method's closure captures the enclosing function's
cells through the class scope. Its body does not use the class namespace
as a lexical environment. The destination binds after class body and base
settlement. The class retains its attributes, method, module name and base.
Decorators, custom metaclasses, class cells, and general descriptor access
are outside the profile.

A stock class call captures the class before preparing the positional
arguments from left to right. It validates the class and the linked base
chain used to select an initializer. Without an initializer, construction
accepts zero arguments. With an initializer, stock allocation gives the
instance a live dictionary. The executor prepends the receiver and uses the
ordinary positional binder to enter the Python frame. The saved constructor continuation publishes
the instance after a `None` result. A reached non-`None` result raises the
stock `TypeError`, and an initializer exception propagates with its reached
heap. Operand-only prepared calls cannot enter an initializer frame.

The ordinary and Finite executors agree on the reached allocation,
initializer entry, return receipt, and final construction result. The seeded
runner retains its published-call settlement. A named instance's `__dict__`
operand validates the instance and class witnesses and reads its current
dictionary handle. Exact dictionary displays use the existing allocation
and comparison rules.

Ordinary linked instance attributes use the same backing dictionary as
the live `__dict__` handle. A checked attribute store looks up the receiver
after evaluating its right-hand side and inserts the field's text key into
that cell. A read checks the instance dictionary before the class namespace
and follows validated single-base links for inherited scalar fields. Missing
attributes deliver the stock `AttributeError` message.

Single-target item assignment evaluates the right-hand side, then the
dictionary receiver, then the key. Item deletion evaluates only the receiver
and key in that order. Both accept a live dictionary handle including an
alias saved before the mutation. Exact scalar and text keys and values use
the existing dictionary equality and insertion rules. A missing deletion
reports `KeyError` with the original evaluated key. A failed preparation
retains the reached heap and leaves the dictionary cell untouched. Ordinary
and Finite execution agree on the write and the reached state. These
mutations are in straight-line linked bodies, including admitted
initializers.

The stock `__dict__` setter evaluates its right-hand side before its
receiver. It checks the receiver's ordinary instance witness and installs
the validated dictionary handle verbatim. An exact dictionary display is
admitted directly at this setter. A non-dictionary value raises the stock
`TypeError` after reached operand effects. The class object exposes a
read-only mapping proxy in Python. The checked setter and deleter reject
changes to that class attribute. General descriptor access and class
mapping-proxy reads are outside this profile.

The instance reference carries its stable identity and class. Its heap
witness holds the current dictionary handle. Deletion detaches that handle
and records a logical empty dictionary. Existing dictionary aliases still
refer to their original cells. Repeated deletion and ordinary missing-name
queries leave the dictionary unmaterialized. The next dictionary read,
stock `hasattr` query for `__dict__`, or ordinary attribute write installs
a fresh cell. Ordinary and Finite execution agree on these updates and
reached failures.

The byte-exact `test_object_class.py` fixture is admitted in full and
completes with supplemental stock bindings under both pinned helper
placements. The four fixed profiles still stop at missing `object` on
line 3 of the admitted full fixture.

A one-method stock class can define `__call__`. The executor captures the
instance before evaluating positional arguments from left to right. It
validates the reached receiver and selects the method from the class and
its linked bases. An instance dictionary entry given the same name has
no effect on slot selection. The ordinary positional binder prepends the
instance. The caller receives the method's result or error with the reached
heap. An instance whose class has no call slot raises the stock
`TypeError`. Ordinary and Finite execution agree on slot selection, frame
entry, receipts and reached effects. Operand-only preparation cannot
enter a method frame.

A checked module `<` or `>` assertion can compare two named nullary
constructor results of the same exact ordinary linked class. The left
constructor settles before the right is read. The live class must have
stock allocation and no initializer, linked base, custom metaclass, or
layout hooks. One retained `__lt__` or `__gt__` method may perform scalar
stores on its receiver before returning a literal Boolean. Direct dispatch
passes the left instance as receiver; if only the opposite method is
present, reflected dispatch passes the right instance instead. The real
linked binder receives both saved objects. Only a Boolean return settles
the assertion; its effects survive a false return. There is no method frame
or receipt on operand or binding failure. Mixed classes, subtype priority,
`NotImplemented`, arbitrary method results, and assertion messages are
outside this profile.

For checked integer list and tuple displays `assert display[C()] == n`,
construction of the display precedes the live constructor lookup. The
runner retains that sequence and invokes the own `__index__` method of the
actual default-constructed instance via the ordinary linked binder. Only
successful return reaches index normalization, bounds and equality. A
returning method's writes survive a subsequent index or assertion fault.
An absent slot on an otherwise supported stock class raises `TypeError`
without entering a method. Bounds use signed 64-bit `Py_ssize_t` as on the
pinned CPython host. Inherited or nonordinary slots, custom construction,
`bool` returns (deprecated in CPython), arbitrary displays, and assertion
messages are outside this profile.

A separate module class profile links one undecorated ordinary method
with one fixed receiver formal and a single explicit `__class__` capture
whose origin is the immediately enclosing class. The checked class suite
has only literal namespace stores before that method and no custom base
or metaclass. A fresh owned cell is reserved for the linked method before
stock construction. The class is written into that cell before the module
binding is published; a failed build exposes neither a class nor the
private cell. A literal namespace entry named `__class__` is independent
of this lexical cell. The stock `self.__class__` operand refuses when a
reached class or base shadows its descriptor rather than substituting
the lexical or actual type. Rebinding or deleting the module name does
not change the capture. A checked nullary constructor-and-method expression uses the
actual allocated instance, normal attribute binding, and the real linked
binder; a failed lookup does not enter a method frame. This path does not
admit implicit `super()`, nonlocal cell writes, custom layout, or subclasses.

A separate assertion checks literal text membership (or non-membership)
against `C.member.__code__.co_freevars`. It reads the live module binding
and the own attribute of a checked stock class. An ordinary method read
on the class returns the unbound function without constructing an instance
or entering the function. The existing code resolver reads the tuple from
that function's checked definition, not from an earlier invocation, the
class namespace, or the contents of any captured cell. The directly linked
method block checks its analyzed path and layout and publishes the ordered
lexical freevar names: empty for a noncapturing method, or `('__class__',)`
for the single checked class capture. A missing root or member, or a
represented scalar member with no `__code__`, stops before metadata.
Inherited receiver lookup, arbitrary descriptors, code-object escape and
metadata mutation are outside the profile.

A checked module can write integer-valued user attributes on plain published
functions and their aliases. These functions get an owned empty heap slot
at publication, separate from code, captures, and definition-time metadata.
Re-evaluating creation at the same code key does not share storage. Reads
and writes follow the live object; the integer RHS is evaluated before the
store receiver. The reached ordinary function read reports a missing user
attribute without looking in globals for that attribute. A checked nullary
function returning a live named object's user attribute can supply the first
actual of the existing equality helper under captured builtins: resolve the
helper first, enter and return from the function, and only then invoke the
saved helper. General descriptors, reserved attributes, and non-integer
writes are outside this module profile.

A checked equality-helper actual may also read a plain attribute from the
return of a named linked call with a single inline nullary, capture-free
lambda. The runner saves the live outer callee, then reads the inner callee,
then creates the fresh function and its owned attribute slot. The binder
passes that object, not its code key; the caller reads from the real return
in the reached heap, which need not be the argument. Preparing a lambda is
not invocation. Linked entry, return, and receipt still require the call to
reach those stages. Arbitrary lambda signatures, capture transport, and
arbitrary nested argument expressions are outside this profile.

The first literal text in a module binds `__doc__` before the remaining
statements. Plain fixed-parameter function definitions retain a leading
literal text in the function's own attribute storage at publication, not
in the linked code or on first read. A leading bytes literal or an addition
of two exact text literals is inert in this bounded function profile and
is not a docstring. A direct stock class with no explicit bases or keywords
puts its leading literal text in the actual class namespace during its suite.
Checked text equality and `is None` read the live module binding, reached
function, or own stock class namespace, with no invocation or metadata
inheritance. Mutable `__doc__`, arbitrary later expression statements,
and decorated/derived documented classes are outside this addition.

A base-free stock class can publish one own `__get__` method with three
checked positional parameters and a capture-free linked body. The existing
class-suite and builder checks still precede publication; publication does
not invoke the method. Straight-line linked assertions can compare a reached
integer name against a literal threshold (`assert name > n`). Neither this
check nor retaining the method admits descriptor lookup or setter dispatch.

A separate checked stock class suite admits direct nullary calls such as
`class B: y = A()` with no explicit bases, class keywords or decorators.
The live suite namespace precedes the module and its builtin fallback. The
ordinary call binder allocates the instance and, when present, runs the
actual initializer with module globals. Suite stores retain that identity;
replacing a key keeps its original position. The class is published only
after the stores complete, and initializer effects survive a later fault
without publishing the class. This namespace is not an instance-attribute
store. Object-valued keys are visible to own-key membership, but ordinary
scalar attribute paths refuse them rather than bypass descriptor selection.

A separate linked store handles the bounded `receiver.member.field = rhs()`
form. It runs the nullary RHS before looking up the receiver, then selects
from the receiver's live stock class suite. It excludes inherited and data
slots before preferring any own instance field. The checked non-data getter
receives the retained descriptor object, the live instance and its actual
class. A successful ordinary store uses the actual returned object and the
saved RHS; either call's earlier effects survive a later fault. A checked
class write can replace an existing instance-valued slot with a scalar while
retaining class identity and key order. This path does not add setters
or class access to descriptors. The companion bare integer assertion
`assert receiver.member.field == literal` repeats the same live selection
and linked getter invocation. It reads an ordinary attribute of that
invocation's actual return before the existing integer comparison and
bare assertion; it never reuses a return from a previous store. This is
not a general chained-attribute expression profile.

The linked body checker separately admits a two- or three-test `and`
assertion that mixes identity and integer equality tests. Identity may use
exact named objects or checked `name.__class__ is name`; the integer test
compares a name to a literal. A nonempty tuple message of up to three
checked items is read left to right only after the first false test. The
message retains live instance references (not field snapshots), integers and
Booleans. Only a completed display allocates a tuple; the assertion carries
that tuple as its sole argument. A test fault does not run the message, and a
message fault takes precedence over the assertion. A base-free stock class
can now publish one own `__set__` using the same capture-free, three-positional
ordinary method path as `__get__`. Class publication uses the stock builder
and retains the actual linked function without running it. A later stock suite
can retain an instance of that descriptor class. After checked setter
publication, bounded module assignments `receiver.member = rhs` admit an
integer literal, name or nullary call as the RHS. They evaluate it first,
then resolve the current receiver, suite entry and descriptor class. A
checked own `__set__` takes precedence over any existing own field. The
executor calls the linked function with the live descriptor, receiver and
saved RHS, preserving effects and faults and ignoring the return for the
assignment. Unsupported targets refuse without a fallback store. Ordinary
stores still refuse possibly descriptor-valued members, and the non-data
getter path still excludes setters before considering instance fields. This
does not add inherited or combined descriptor slots or class access.

After a checked setter-assignment site, a separate bounded comparison can
read an ordinary field on the current binding of that receiver name. Both
`receiver.field == rhs` as an expression statement and its message-free
`assert` form save the field before evaluating the right operand, even if
that operand calls a function that mutates the receiver. The comparison
uses the reached numeric values (including bool/int equality), not the
setter argument. The expression statement discards the comparison result;
the assertion raises a bare `AssertionError` if false. A failed field read
prevents RHS evaluation in both forms.

A separate assignment profile updates an ordinary own numeric field on a
live flat stock class. The source hint identifies a class name, not a saved
class object. An integer literal, live name or nullary RHS call settles before
resolving that name. The update replaces the class cell in place, retains
field order, and is visible to aliases and existing instances. This profile
excludes inherited classes, custom metaclasses, suites with descriptor-valued
entries, copied namespaces, method-bearing classes and reserved fields. It
does not make `setattr` available or route writes to a rebound non-class object.
After a checked class field store, a message-free `assert instance.field == rhs`
can reuse the same ordered field comparison as the setter readback. Results
of checked nullary calls to class candidates and their name aliases are
lowering hints only. At execution the comparison reads the current linked
instance: an own field shadows an ordinary class field, otherwise lookup
uses the live class. A preceding checked getter publication can also admit
this assertion without a prior store. If the live class suite contains the
member, classify it before considering an own shadow. An exact non-data
getter enters with the saved descriptor, receiver and actual owner; preserve
its effects and return or fault before evaluating the RHS. An unclassified
slot or failed getter never falls through to a plain read. This path neither
performs a store nor supplies `getattr` or `setattr`.

After a checked getter publication, a message-free comparison can also read
a class member whose own suite contains a checked construction site. This
source hint follows checked class aliases; it does not establish what the
live slot contains. Authenticate the live owner as a flat stock class and
classify the descriptor in its own suite. This is
class-namespace access: the getter receives the real descriptor, `None`,
and the live owner. It does not read an instance dictionary, consult a
custom metaclass, follow inherited slots, or treat an unclassified slot as a
scalar. Reserved class and metaclass members are outside this profile.

Checked method assertions can use two or three identity tests, optionally
mixed with named integer tests. They short-circuit left to right. The
message-free conjunction can test a named operand against the singleton
`None`; the tuple-message path reads its message only on failure and retains
actual live instance and class identities along with the admitted scalars.

A checked nullary class-call destination or its alias can also admit
`instance.field = rhs` at module scope. The existing assignment transport
saves the RHS before looking up the live receiver and first attempts the
checked `__set__` dispatch. Its errors never fall through to an ordinary
store. Without a selected setter, a separate guard must establish a live
flat stock instance whose class has only ordinary scalar fields, no methods
and no genuine class suite. The bounded ordinary branch accepts integer and
boolean values and updates the actual instance dictionary in place, without
changing its class or instance identity. Inherited slots, unclassified
suite members, and potential overrides refuse; no builtin is supplied.

A two-positional-name call involving a constructor-destination candidate
may use checked live module lookup for the callee and both actuals. It saves
them in that order, then uses the ordinary binder, including for rebound
user functions. A missing captured builtin does not fall through to the
Seeded ambient table. If the reached callee is the equality helper, the
successful same-instance case is supported only after checking the live
instance and an exact flat, method-free owner with no possible equality
override. This is default equality, not a generic identity shortcut.
Distinct instances and custom equality remain outside this profile.

If the existing call profiles do not admit a named call, one to four
positional actuals may use checked live field reads. At least one actual
is a plain attribute of a syntactic instance or class candidate; the
others can be field reads, names, or scalar
literals. Ordinary, Finite and Seeded save the live callee, then evaluate
each actual once in source order before calling the ordinary binder. The
reached receiver, not the hint or the current global class name, determines
lookup. Own instance fields have the usual precedence over plain class
fields. A possible descriptor slot, custom lookup, or unclassified owner
refuses without reading through a shadow or invoking a getter. Direct
class fields use the live flat owner and scalar overlay check shared with
class writes. Inherited or custom metaclass cases and unclassified class
namespaces refuse. Nested calls and effectful getters are outside this
actual profile. A failed read prevents any further actual evaluation,
frame entry, or call receipt. A scalar alias binding does not invalidate
unrelated class candidates; neither a candidate nor a saved class name
proves a live owner.

The seeded runner can publish a live instance returned by a checked
straight-line factory. The factory must be a recorded publication with
the existing integer factory operands. Its linked body tracks local class
definitions, calls to those classes, and their aliases through the return.
Subsequent flat calls and nested module arguments dispatch through the
ordinary executor when the operands have ordinary value representations.
The byte-exact `nesting-through-class.py` fixture completes under both
pinned helper placements with explicit stock `__build_class__` and module
`__name__`. Its two factory results retain different enclosing cells. The
four fixed profiles admit the pin and stop at missing `__build_class__`
on line 2.

A module call can use the result of a named factory as its callee. The
ordinary executor finishes the factory in a private slot before preparing
the outer operands. A checked linked class uses the existing construction
and initializer continuation. Factory failure leaves the reached heap and
skips the outer operands. The seeded runner uses the recorded publication
and the existing integer factory operands, then passes the saved result to
the outer call. It publishes the destination only after that call settles.

An ordinary attribute read validates the named instance and consults its
dictionary before searching its class and linked bases. A class scalar
shadows an inherited method of the same name. A linked function found in
the class namespace binds the original receiver and retains its lexical
cells. Reading the bound method into an alias fixes that receiver even if
the source name or instance field is changed later. A method call uses the
ordinary positional binder with the saved receiver prepended. Attribute
lookup resolves before call operands. An instance call uses the type slot
directly. Explicit `instance.__call__` reads use ordinary attribute
precedence, including an instance dictionary entry with that name.

The module attribute forms cover names introduced by chained construction
and their aliases. They include an attribute binding, a named receiver’s
attribute call, and an attribute read or call as a module call argument. General descriptor protocols, class-object attribute reads,
bound method identity, and user frame entry during operand-only preparation
are outside this profile. The byte-exact `bound-and-free.py` fixture
completes under either pinned helper placement with the explicit stock
class builder and module name. The four fixed profiles admit it and stop at
missing `__build_class__` on line 4.

A recorded seeded factory can also publish a linked class for later
construction through the live module binding or an alias. Its straight-line
body tracks class definitions and copies through the returned slot. The
ordinary executor completes the factory and the seeded bridge checks the
returned class against the reached heap before publishing it. Later calls
use the ordinary class constructor and initializer continuation. A failed
factory or constructor preserves the previous destination and reached heap.

A chained assignment can enter a recorded closure factory and the actual
function it returns, with one integer literal or live name per call. The
factory is selected before its operand and completes before the second
operand reads the reached namespace. Both ordinary binders use the live
function descriptors; the captured provider is used when present. A failed
operand or binder attempt has no entry receipt. A fault in either frame
keeps reached writes and prevents destination binding. In `locals-function.py`,
this delivers the missing `locals` from the second frame without supplying
it or reaching the checks after the chained assignment.

At a top-level unpack, a one-integer call can enter a recorded factory
that constructs and returns two distinct closure locals. With captured
builtins, the live callee and the body's admitted reads use the captured
provider and reached writes. The captured body permits straight-line
local/global stores and assertions with plain operands, but no further
calls or namespace mutation. Ordinary entry, closure allocation, shared
cells and ordered unpack still belong to the executor. A failed body
retains earlier writes; a failed unpack retains the returned pair's effects
but does not bind targets. There is no new route for protected sites or
arbitrary tuple-returning callbacks, and a later missing captured callee
stops before evaluation of the returned function actual.

The stock `isinstance` path for a linked instance uses the live instance
and class witnesses. It follows earlier linked base identities to the end
of the chain and tests class identity, including the runtime class itself.
A validated linked instance also matches stock `object`. The checked
linked classinfo profile includes scalar non-type errors. The existing
seeded numeric cases use their own projections.

A module assertion can call the exact stock `isinstance` or `issubclass`
with one subject and one classinfo argument. The classinfo may be a scalar
leaf or a tuple display nested to the checked depth. The runner saves the
live callee, reads the subject, and prepares all leaves in source order.
Named nullary operand calls use ordinary immediate dispatch and retain any
reached allocations. After preparation, classinfo scanning stops at the
first match or error. An empty tuple is false, even for a non-class
`issubclass` subject. The reached failing leaf checks the exact argument
error. The ordinary and Finite runners share this preparation and use the
same stock class relation and linked-instance ancestry.

Unchanged `testisinstance2.py` and `testissubclass2.py` complete with supplied
stock bindings in either placement. Each fixed run reaches the missing
probe name. The custom metaclass declarations in `testisinstance1.py` and
`testissubclass1.py` remain a separate boundary. Arbitrary tuple values as
classinfo, unions, custom class hooks, and tuple delivery to a shadowing
callable are outside the checked profile. Run the differential with
`python3.13 -I scripts/check-python-stock-classinfo.py --upstream /path/to/pinned/rigorous`.

The byte-exact `class-bases-scope.py` completes with explicit stock
`__build_class__`, module `__name__`, stock `isinstance` and `NameError`, and
the pinned truth and fail helpers in either placement. The published class
retains its local base identity. Evaluating the missing module callee `C`
on line 18 raises `NameError`, which the stock handler catches before any
assignment to `c`. The else call is skipped. The four fixed profiles admit
the full fixture and stop at missing `__build_class__` on line 4.

The adjacent keyword discard profile checks a bare call immediately
after its undecorated function definition. The definition has one required
positional-or-keyword parameter without an annotation. The call has one
`**` mapping literal with one string key and one integer literal value.
The key must equal the parameter's code points. The typed plan records
the adjacent publication and the one-slot argument mapping. The runtime
reads the live function binding and invokes it through the ordinary
positional executor with that integer. The seeded selector requires a
published function with one slot and records the ordinary completion
and reached heap. The call's result is discarded.

An undecorated module function can have one keyword-only parameter with
an integer literal default when its body is a single message-free assertion
comparing that parameter to an integer literal. The checked linked entry
retains the literal and accepts zero positional arguments. After the
ordinary binder accepts omission, a store initializes the parameter's
local slot without touching the heap. A call through an alias uses its
function's own saved literal. Seeded discard uses its existing published
zero-argument selector and settlement rule. Explicit positional values
fail ordinary arity checking. Explicit keyword arguments, dynamic
defaults, and introspection of these defaulted definitions are outside
this profile.

Checked function bodies can add and multiply integer literals and values
read from fast locals, owned or forwarded cells, and live module globals.
The operations can nest. The executor reads the left operand and then the right operand
before checking their types. Booleans contribute 0 or 1 and the result is
an integer. A plain function or `None` operand raises `TypeError` after
both reads succeed. This value profile covers integer arithmetic without
custom operator methods or sequence concatenation. The ordinary and Finite
runners share operand evaluation, and the seeded runner uses it when an
existing selector admits the call.

At module call sites, deeper argument nesting, arithmetic operands,
and keyword or unpacked arguments outside the adjacent discard shape
are rejected. The seeded runner supports these
nested instructions within its [closed call profile](python-seeded-module-runner.md).
The CPython regression checks
result placement, lookup and argument error order, and residual bindings.
The Lean regression also checks the call-entry order across a live prefix.
The ordinary module runner also accepts a message-free `assert not test`
when `test` is an existing module operand. It evaluates the operand once,
propagates evaluation errors, and succeeds exactly when the result is
false by the ordinary truth rule. This includes a name bound to a
returned `None`. The seeded runner also handles this instruction for
its existing [seeded operands](python-seeded-module-runner.md).
[Module-call runner](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Thms.lean)

```sh
make check CHECK_TARGETS=+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms
```

### Checked local-module and direct-child imports

`Run.compileWithLocalModules` accepts an explicit, closed
`LocalModules.Manifest`. Its checker takes module names, origin strings and
source ASTs. It admits up to 32 entries and up to 32 distinct scalar or text
literal assignments per entry. Package inputs are supplied separately as
already initialized literal namespace snapshots. Each two-component module
name requires its declared top-level package. The profile assumes one
manifest per source run, a stock import binding, and an initially empty
registry of reached children. The modeled runner resolves from the manifest
without consulting the host.

A flat import binds its module. A direct dotted import resolves the full
child name before binding the top-level package or the leaf when an alias
is supplied. First resolution of the child publishes its stable module
identity on the parent. Earlier parent aliases see the publication.
The reached child remains available for repeated imports and protected
suite continuations. An unresolved child leaves the caller's existing
binding and reached registry intact. The native Ordinary and Finite
prefix correspondence covers publication, ordered writes and error delivery.

Absolute named imports from a flat module or direct child resolve once and
publish members in source order. A missing member raises `ImportError`
with the supplied origin in its message. A missing manifest entry raises
`ModuleNotFoundError`. For wildcard imports the module must supply an
explicit `__all__` with up to 32 checked literal names in a list or tuple.
Each named attribute is read and bound in that order. A missing listed
attribute raises `AttributeError` after the earlier writes, and leaves
later destinations alone. Module paths can be observed in the checked
member-equality and identity assertions.

The default compiler requires an explicit manifest at the supported
import sites. The legacy replay links unchanged `testimport1.py` to
unchanged `module1.py`. For unchanged `testimport2.py` it links the original
`package1/module2.py` as a child of a prepared package snapshot with the
observed scalar exports. CPython 3.13.5 executes the real package
initializer and its relative `module3` cycle from a cold registry.
`testimport2.py` still uses the prepared interface; the cold profile below
admits only top-level package imports, not that fixture's direct-child and
wildcard sequence. The fixed namespaces leave `ImportError` and `NameError`
unavailable to the respective fixture handlers. The supplemental stock
recipe supplies both explicitly.

The profile excludes deeper package paths, relative and function-level
imports, comma-separated plain imports, implicit child loads from
`from package import ...`, wildcard imports of packages or modules
without explicit `__all__`, module metadata and mutation, custom import
hooks, cache manipulation, and general initialization.

### Checked cold package with one reentering child

`LocalModules.Manifest.checkCold` checks the **bodies** of one top-level
package initializer and its single direct child (up to 32 statements each).
The parent executes integer writes, then one `from .child import member`.
The child executes integer writes, `from . import member` (optionally with
an alias), and integer equality assertions. The child must end by writing the
integer member the parent requests. The optional final parent assertion
must test exactly that imported literal; fallible parent code after a child
succeeds is not admitted.

The cold state machine registers the empty parent, executes its prefix, and
registers the empty child. The reentry reads the parent's **reached** binding;
there is no snapshot and no second initialization of the parent. Execution
publishes the finished child before the parent binds the child's member.
An absent parent member raises the CPython 3.13.5 partially initialized
`ImportError` in this closed-loader setting. Failure in the child removes both
provisional entries; the state machine retains the executed prefix in its
trace. There is no supported observer that escapes with either provisional
object. The native import instruction commits the two completed registry
entries on success, binds the parent's stable value, and reuses it on later
imports. The Ordinary and Finite evaluators share this preparation, and the
Finite projection covers the fresh success, reuse, and failure cases.

The legacy replay admits unchanged `testimport3.py` with the unchanged
`package1/__init__.py` and `package1/module3.py`, checked by SHA-256. The
independent CPython differential checks repeated imports, a live overwritten
parent binding, child aliases, publication, missing-member and assertion
failures, and the excluded late-parent-failure case. In CPython that last
case leaves the successful child cached after the parent is removed.

A run supplies one cold manifest, a stock import environment, and an
initially empty registry for its entries. The caller may import the top-level
package by name or alias and observe its scalar members and published child.
The profile excludes external direct-child and `from` imports into the cold
package, implicit submodule fallback, escaping provisional objects, mixed
cold and prepared entries, arbitrary cycles, other relative forms, hooks,
ambient resolution, metadata, and cache mutation.

```sh
lake build --wfail +Silmaril.Languages.Python.Core.Closure.Finite.Executor.Examples +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms
python3.13 -IB scripts/check-python-cold-package.py /path/to/pinned/rigorous /tmp/cold-package.json
```

### Prepared stock `types` profile (CPython 3.13.5)

Pass `some LocalModules.Manifest.stockTypes3135` to
`Run.compileWithLocalModules` to select a closed environment with the stock
`Lib/types.py` already initialized and cached. This is a source-loaded
standard-library module, not a builtin. The ready module corresponds to
CPython 3.13.5 `Lib/types.py` (SHA-256
`74516af714d270b59d67e5ae5e60a02cb4ff32ecdd373e165ad1d780fbfd2c5d`).
The model does not run its initializer, search the host or assume that a
same-named local file is stock. Default compilation does not select the
profile. It assumes the stock import binding and excludes mixed registries,
other imports (including `from` and dotted forms), custom importers, and
cache or module mutation.

A plain import or aliased import binds the same reached module without a
second allocation. Qualified reads can supply a binding or a positional
argument. Source lowering uses only the syntactic import receiver
candidates, without knowing the module or member name. At runtime the
read uses the live receiver. The certified module exposes these ready
class identities from CPython's `Lib/types.py`:

| Export | Exact CPython token | Native name |
| --- | --- | --- |
| `GeneratorType` | `PyGen_Type` | `generator` |
| `BuiltinFunctionType`, `BuiltinMethodType` | `PyCFunction_Type` | `builtin_function_or_method` |
| `TracebackType` | `PyTraceBack_Type` | `traceback` |
| `CodeType` | `PyCode_Type` | `code` |
| `FrameType` | `PyFrame_Type` | `frame` |
| `FunctionType` | `PyFunction_Type` | `function` |
| `MethodType` | `PyMethod_Type` | `method` |
| `CellType` | `PyCell_Type` | `cell` |

These are classes with metaclass `type`, not native instance values or
substitute constructors. A same-named local module still uses its own
checked exports.
The audited deleted `_g` export raises the stock `AttributeError`; other
stock members, including lazy exports, are refused rather than reported
missing. The protected local builder handles only the audited ineligible
singletons. Live tracebacks, code, frames or method objects, metadata, and
arbitrary member lookup remain out of profile. Native class construction is
limited to the exact nullary cell case below.

The exact imports through line 7 of both `testclasses5.py` and
`testclasses6.py` complete. In Ordinary with `Seeded.stockSliceSeed`, #5
completes through line 16 and through the subsequent function definition
on line 21. At lines 10–16 each native class token reaches the collector and the helper
catches the ineligible-base error after the body, without publishing `A`
or reaching its assertion. Bare `slice` comes from normal live
module-global/builtin lookup, not from the `types` manifest. The opt-in
stock binding denotes `PySlice_Type`, does not override a module global,
and does not model construction or slice instances. Without the binding,
the same line-16 prefix gives `NameError` before dispatch; empty and legacy
seeds are unchanged.

### Checked nullary native class rejection

The exact stock `PyGen_Type`, `PyCFunction_Type` and `PyFrame_Type` tokens
have metaclass `type` and no `tp_new` after readiness. For a checked nullary invocation,
[`type_call`](https://github.com/python/cpython/blob/v3.13.5/Objects/typeobject.c#L1944-L1999)
raises `TypeError: cannot create '<native name>' instances` before allocating
an instance or invoking an initializer. Other exact classes reach a
constructor wrapper whose own signature rejects the empty call before
argument conversion, its implementation body, or instantiation:

| Stock class | Reached validation | `TypeError` message |
| --- | --- | --- |
| `TracebackType` | [`tb_new`](https://github.com/python/cpython/blob/v3.13.5/Python/clinic/traceback.c.h#L22-L73) requires four arguments | `traceback() missing required argument 'tb_next' (pos 1)` |
| `FunctionType` | [`func_new`](https://github.com/python/cpython/blob/v3.13.5/Objects/clinic/funcobject.c.h#L152-L203) requires `code` and `globals` | `function() missing required argument 'code' (pos 1)` |
| `MethodType` | [`method_new`](https://github.com/python/cpython/blob/v3.13.5/Objects/clinic/classobject.c.h#L34-L53) requires two positional arguments | `method expected 2 arguments, got 0` |

Ordinary resolves the live callee and prepares operands as for other calls,
then delivers the defined error to the reached handler. Saved aliases retain
identity; a different value with the same name does not select these rules.
The failure does not settle the destination, allocate a native instance, or
run an initializer. Live filter lookup and bare re-raise use the same
protected-call route. Nonempty argument lists, keyword forms, and other
native constructors remain outside this profile.

### Checked nullary empty-cell construction

For a checked nullary invocation of the exact `PyCell_Type` token, Ordinary
returns a fresh cell reference with no payload. It reserves one unbound slot
at the heap frontier; it does not store Python `None`, reuse a captured cell,
or modify closure tuples. This follows CPython 3.13.5
[`cell_new` and `PyCell_New`](https://github.com/python/cpython/blob/v3.13.5/Objects/cellobject.c#L9-L50):
zero arguments leave the initial C pointer NULL, and `PyCell_New` allocates
a new exact cell. There is no initializer. The same call path settles a
successful binding or discards the value, preserving the reached allocation
if later code raises. The monotone heap models the reached allocation, not
when CPython reclaims a discarded object. Nonempty calls are out of profile,
including `cell(None)`, which in CPython stores `None`. Keyword calls, direct
`__new__`, and cell contents reads and writes are not added.

With the explicit stock manifest, unchanged `testclasses6.py` catches the
six `TypeError`s and completes through line 21. On line 22 `t()` succeeds
on helper line 3, then helper line 4 raises `AssertionError` with no message.
The live `except TypeError` does not match. This whole run agrees with
CPython's terminal exception and preserves the earlier `CellType` binding;
it is not normal completion. The Seeded fixture still stops at its first
native call (line 9), and its direct native-call adapter is not expanded.
Default compilation still requires the manifest. `scripts/check-python-stock-types.py`
checks exact hashed prefixes, aliases and rebinding, reached allocations,
terminal exceptions, and refusals.

### Checked closure-tuple reads

Ordinary supports standalone `target = f.__closure__` and
`target = factory().__closure__` with a named nullary caller. It resolves
the live receiver; if there is a call, it calls once and reads the
returned value only on success. The destination is bound only after a
successful read. A checked capture-free function reads as `None`. Each
single-capture function created by the linked closure operand gets one
fresh tuple holding its linked cell address, even when the cell is still
unbound. Repeated reads and function aliases preserve that tuple identity.
Separate closure creations may share cells, but not tuples. Reads do
not allocate, copy cell contents, or change the linked capture map.
Multi-capture functions still execute, but their `__closure__` reads are
refused: internal capture slot order need not equal CPython's tuple order.

This follows CPython 3.13.5's [`compiler_make_closure`](https://github.com/python/cpython/blob/v3.13.5/Python/compile.c#L1778-L1832)
and the read-only [`func_closure` member](https://github.com/python/cpython/blob/v3.13.5/Objects/funcobject.c#L567-L582).
Exact `int`, `bool` and `None` receivers give `AttributeError`; other
unmodeled receivers and invalid tuple witnesses are profile failures.
Ordinary can also bind `f.__closure__[index]`,
`factory().__closure__[index]`, or either expression followed by
`.__class__`. It uses the existing checked index operand profile, including
live name reads, and the stock tuple rule for signed indices, Boolean
indices, negative normalization, and bounds and overflow errors. A name
bound to a checked closure tuple can use the existing sequence subscript
path. The closure attribute is read before the index expression; a returned
`None` still lets the index expression run before subscription fails. An
index error never reaches the class read or replaces the destination.

A successful index returns the original captured cell address, not the value
stored in it. The exact class read only checks that the cell is live; an
unbound cell has the same class as a bound one. The resulting token is the
canonical `PyCell_Type`, also produced by the explicitly provisioned stock
`types.CellType` export ([`Lib/types.py`](https://github.com/python/cpython/blob/v3.13.5/Lib/types.py#L19-L24),
[`tuplesubscript`](https://github.com/python/cpython/blob/v3.13.5/Objects/tupleobject.c#L765-L775),
[`object_get_class`](https://github.com/python/cpython/blob/v3.13.5/Objects/typeobject.c#L6304-L6308)).
The Seeded module adapter still refuses the closure observation instruction.
Arbitrary index calls, slice indices, and cell content observations are
outside the profile. In the protected local class route,
a singleton holding this exact token has stock metaclass `type` but lacks
`Py_TPFLAGS_BASETYPE`. After the body, `best_base` rejects it with
`TypeError: type 'cell' is not an acceptable base type`, before allocation
or publication. This does not admit mixed base vectors or other builders.

With the explicit stock profile, both unchanged whole fixtures compile.
`testclasses5.py` completes in Ordinary: it binds the observed class on
line 23 and catches the singleton base error from line 24. Without the
prepared stock manifest the whole source still fails compilation.
`testclasses6.py` binds the observed canonical cell class on line 21;
its line-22 call allocates a separate empty cell before the helper's
terminal assertion. The scripts
`check-python-closure-observation.py` and
`check-python-stock-types.py` compare identity, reached effects, index errors,
and exact fixture prefixes against stock CPython 3.13.5.
