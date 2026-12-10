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
[Shared value and syntax definitions](../../../Silmaril/Languages/Starlark/Lists/Defs.lean)

The existing call evaluates the callee and operands left to right, expands
`*` and `**`, and dispatches on the resulting callable value. For these
built-ins, a nonempty expanded keyword list fails before arity or operand
type checks. For example, an empty `**{}` expands to no keywords. Errors
carry the built-in ID and the offending keyword, arity bounds or value.
Earlier operand effects persist on failure, and the call destination is
written only on success. Built-in dispatch uses no lexical activation or
declaration-stack entry.
[Call definitions](../../../Silmaril/Languages/Starlark/Functions/Defs.lean)

| Built-in | Positional arguments | Values and store |
| --- | --- | --- |
| `bool` | Zero or one | Existing truth rules for all supported values. The zero-argument result is `False`. |
| `len` | Exactly one | List, tuple or range length, dictionary entry count, or string and element-view byte length. Other represented types give a type error. |
| `type` | Exactly one | A string naming the existing value tag, including `NoneType`, `function` and `builtin_function_or_method`. |
| `repr` | Exactly one | Bounded quoted string text, scalar spellings, and bounded acyclic list, tuple, dictionary, and set text. |
| `str` | Exactly one | Passes existing strings through, transcodes direct `bytes` to ordinary text, and shares the supported scalar and aggregate spellings with `repr`. |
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
[Built-in definitions](../../../Silmaril/Languages/Starlark/Functions/Builtins/Defs.lean)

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

Both builtins share the decimal integer, Boolean, `None`, and
[scalar float spellings](#scalar-float-text) with `format`. For Starlark
strings, `repr` uses the same
[checked quoting](#bound-string-format) as `!r`. It returns ordinary
UTF-8 text, including for raw inputs. It escapes malformed bytes and
preserves the valid encoding of U+FFFD where printable. The quoting
pass checks the exact byte length before assembly. Scalar spelling is
measured before returning a new result. The checked cap is 65,536
bytes for either new result, whereas pinned Go also returns larger
results. `str` returns its existing string value with the original
bytes and carrier. No new string is constructed and there is no size
check on that identity path. A separate host control checks this on a
65,537-byte raw string. Direct binary arguments use the separate
[transcoding contract](#binary-str), not this identity or quoting path.
[Renderer and state theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Thms.lean) · [UTF-8 quote theorem](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringQuote/Thms.lean)

[Scalar and call controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringRenderChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#stock-repr-and-str)

### Acyclic list and tuple text

Pinned Go's stock `repr` and `str` call the list/tuple's `String` method,
which starts `writeValue` with an empty ancestor path. Lists use brackets;
tuples use parentheses, with a comma before the closing parenthesis only
for a singleton. Both join fields in order with `, ` and quote nested
strings even under `str`. The scalar float spelling is unchanged. A list
address on the active path marks a cycle, including through a tuple.
Sibling references to the same list are not cycles: each renders the
contents of that address in the reached heap. Go writes `[...]` for the
reentered list; the checked slice rejects it with `renderListCycle`, not
an abbreviated output. Tuples do not add a path entry in either renderer.
[Pinned Go writer][go-write-value] · [Pinned list][go-list-string] · [Pinned tuple][go-tuple-string]

The renderer computes an ordered plan in the reached heap without
changing it, for stock `repr` and `str` and for the supported text fields.
It reuses the checked scalar and string quote rules and visits children
left to right. Unsupported leaf values, including ranges, views, and
callables, fault at that leaf. Reached address and kind errors are distinct.
The checked profile allows 64 entering containers on a branch and
262,144 traversal tasks per call (visits, continuations, and separately
emitted delimiters).
After a successful traversal it also limits the sum of quoted input bytes
across occurrences to 262,144, then measures the exact output and checks
the existing 65,536-byte cap before assembly. Call argument/arity faults
still precede rendering, and reached leaf or cycle faults precede output
preflight. Go does not impose these profile limits.

[Stock heap and reached-state agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Aggregate/Thms.lean) · [Stock source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/AggregateTextChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#acyclic-list-and-tuple-text)

### Ordered dictionary text

A dictionary renders as `{key: value, ...}` in the order of its live
entries. Its stored key is printed before its value, using the same
recursive quoting and scalar spelling for both; cached equality codes are
not printed or used to sort. Pinned Go follows the table's insertion chain:
new entries append, an overwrite retains the key and its position, deletion
unlinks it, and rehashing reinserts in chain order. The checked heap already
stores entries in this order (`putEntry` retains the old key on overwrite,
`eraseEntry` removes it, and reinsertion appends). For example, writing `1`
over a stored `1.0` keeps `1.0` in the rendering until that entry is deleted.
[Pinned writer](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1473-L1502) · [Insertion and growth](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L78-L175) · [Deletion](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L285-L326)

The ancestor path distinguishes lists and dictionaries, including cycles
that go through both and through tuples. As in Go, dictionary value descent
adds its dictionary to the path; key descent retains the incoming path
(checked hashable keys cannot contain mutable containers). Sibling aliases
render independently. Reentering a dictionary faults with `renderDictCycle`
rather than Go's `{...}`. The depth and traversal budgets also apply to
keys and values, and both contribute to the quoted-input allowance. A key
or value without checked text support remains a first reached fault.

Go sets also use the table's insertion chain; see [ordered set text](#ordered-set-text).
[Source and oracle controls](../../../scripts/starlark/unicode/README.md#aggregate-interpolation-fields)

### Ordered set storage prerequisite

Pinned Go's `Set.Insert` inserts an element as a key with `None` as the
payload. Its writer emits `set([`, the live stored members' recursive
`repr` spellings in insertion order separated by `, `, then `])`.
The empty spelling is `set([])`. Duplicate insertion leaves the original
representative and its position intact (including `1.0` followed by `1`).
Removal unlinks the selected member, reinsertion appends, and growth
rehashes in the existing chain order.
[Pinned insertion](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1229-L1236) · [Pinned writer][go-write-value]

`Lists.GoSet.Storage` reuses the checked Go table model. Its detached
operations read key data from the reached heap and return separate
successor storage without editing the language state; the independent
rules specify the linked member sequence, updates, faults, and exact
reached-state behavior. The inherited hash/probe profile admits scalars
and supported tuple keys, and admits supported text keys with a supplied
hash seed. The detached model does not mutate the runtime heap.

The [heap allocator](../../../Silmaril/Languages/Starlark/Lists/GoSet/Runtime/Thms.lean)
projects omitted, list, or tuple operands from the reached state. Its
seed-free scalar-key profile admits `None`, Booleans, integers, and floats.
List, dictionary, set, and range keys fault as unhashable; other key
families are outside this profile. It charges one step per input occurrence,
even for a duplicate, and stops before reading key 1,025. It inserts into
ordered storage and appends one fresh set cell only after success. That cell
stores the live member projection, not a reconstructed bucket layout.
All faults preserve the full reached state. Existing aliases share an
address and freeze flag; distinct allocations do not. A guard-only check
reads a correctly typed cell before checking frozen and active iteration,
in that order. No code can edit a published set through the generic cell
edit. The allocator does not acquire a language iterator or expose
methods or general set operators.

[Storage rules and proofs](../../../Silmaril/Languages/Starlark/Lists/GoSet/Thms.lean) · [Storage oracle](../../../scripts/starlark/unicode/README.md#ordered-set-storage) · [Heap oracle](../../../scripts/starlark/unicode/README.md#host-set-heap)

### Opt-in set constructor

`Frontend.Module.runUtf8 source (profile := { set := true })` admits the
stock `set` value; the default still rejects an unbound `set`. The flag
only affects the universal lookup after lexical resolution rules out a
shadowing binding. The builtin can be aliased and called through that alias.
This matches the gate of pinned modern Go's `ExecFileOptions` with
`FileOptions{Set: true}` (legacy `ExecFile` has a different default).
[Pinned resolver](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/resolve/resolve.go#L438-L447)

The ordinary call rules evaluate the callee and admitted argument expressions
in order and expand admitted spreads before builtin dispatch. The constructor
then rejects the first keyword, checks for at most one positional operand,
and only then projects it from the reached heap. An earlier argument fault
wins over these checks. The independent `Invokes` rules compose with the
ordered argument and expansion rules and the heap allocator's `Allocates`
judgment; `invokes_iff_invoke` includes the full result and state, and
`invoke_set_error_preserves` rules out any edit by a failed constructor.
The module returns the restored residual state without publication on error.
[Pinned constructor](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L998-L1015) · [Pinned call checks](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/unpack.go#L205-L235)

Only omitted, list and tuple constructor operands, the scalar-key profile,
and at most 1,024 input occurrences are checked. Go accepts additional
iterables and keys and has no such occurrence bound. The constructor
oracle compares **individual ordered members** through host observation,
not whole-set text or language iteration. It uses Go's partial globals only
to observe effects on an error, not as a Lean publication model.
[Constructor source and oracle controls](../../../scripts/starlark/unicode/README.md#opt-in-source-set-constructor)

### Read-only set membership

`key in target` and `key not in target` now admit reached set cells. Each
operand evaluates once, left before right; an operand fault skips the
lookup. The typed set read precedes query validation. An unhashable query
faults even against an empty set, and `not in` negates only success. The
lookup leaves the entire reached state unchanged, including the heap,
iterator bookkeeping, and aliases. It also works on frozen or active cells.
The opt-in flag still affects only resolution of the stock `set` binding.

At the Go pin, ordinary binary compilation emits the left expression, the
right expression, then the operator; `not in` is `in` followed by `not`.
`Set.Has` delegates to the table lookup: hash the query before checking for
an empty table, reserve zero, scan matching hashes in the selected bucket,
and propagate hashing or equality faults (unlike mapping membership).
Tuple hashing recursively hashes the fields; reached tuple equality can
fault on depth. The checked runtime only admits `None`, Booleans, integers,
and floats as queries, just as for construction. It uses the same scalar
codes as the storage profile, with exact integer/float aliases, equal signed
zeros, Go's NaN equality, and Booleans separate from numbers. It does not
hash rendered text, rebuild a table, or consult tuple key caches.
[Pinned compiler](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1438-L1442) · [Evaluator](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1030-L1072) · [Lookup](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L177-L202) · [Set.Has](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1229-L1238)

List, dictionary, set, and range queries give `.unhashableKey`. Other
non-scalars, including strings, tuples, functions and methods, give
`.setKeyProfile`, even when Go would return a miss or fault while hashing a
tuple field. Each lookup validates the entire stored snapshot in order,
visiting at most 1,024 members before a `.setWorkLimit` fault. This checks
malformed host cells even after an early matching representative; an early
invalid member faults before later work. A stock constructor cannot publish
an oversized or non-scalar snapshot. This is a checked bound on member
visits, not a Go bound or a wall-clock limit on exact scalar arithmetic.

`contains_iff` covers exact Boolean and fault rules; `apply_setMembership`
returns that result (or its successful negation) in the exact reached state.
`collected_related` and `membership_related` connect the published member
projection to the checked table's scalar lookup contract. The frontend's
existing comparison and module rules account for operand effects and
nonpublication on failure. This slice does not add mutation, language
iteration, other set operators, or cycle text.
[Rules](../../../Silmaril/Languages/Starlark/Lists/GoSet/Snapshot/Thms.lean) · [Storage agreement](../../../Silmaril/Languages/Starlark/Lists/GoSet/Membership/Thms.lean) · [Same-source Go oracle](../../../scripts/starlark/unicode/README.md#read-only-set-membership)

### Bounded set iteration

Function-body `for` suites and admitted list and dictionary comprehension
clauses can iterate a reached set cell. The source expression runs once,
before acquisition. The typed read checks the entire ordered snapshot
against the existing scalar profile and 1,024-member limit, before binding
any item or running a body, even if the body would break immediately.
A bad address/kind or member fails in the reached operand state; a 1,025th
member faults before reading its key. Valid cursors yield the original
stored representatives (for example `1.0` and `-0.0`), not their numeric
codes, in insertion order. This is a per-acquisition bound, not a global
limit on nested iterations, body work, or scalar arithmetic.

At the Go pin, `Set.Iterate` delegates to the hash table. Every acquisition
starts at the head and follows the insertion chain. Unfrozen iterators
increment the shared table count; `Done` decrements only while unfrozen.
Mutation checks frozen before active. The compiler sends `continue` back
to the same cursor and `break` or exhaustion to `ITERPOP`; the interpreter
retires the remaining iterators on return or error. A frozen table can be
iterated without counting a mutable guard.
[Pinned set](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1229-L1238) · [Hash-table guard](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L330-L340) · [Iterator](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L393-L418) · [Compiler](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1174-L1195) · [Interpreter](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L397-L425) · [Deferred cleanup](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L105-L112)

The checked snapshot is safe to traverse: no method can edit a frozen set
or a set with an active address guard. An empty `set.clear` can succeed
under either guard, but it never writes.
Unfrozen acquisitions install one address guard
per loop; nested aliases own separate cursors and duplicate guards. A
frozen acquisition installs no guard. `acquiresSet_iff` gives exact typed
read, snapshot validation, and cursor/guard agreement. `setForRuns_iff`
composes it with the independent cursor rules, preserving the full body
outcome except for restoring the operand's iterator stack on exhaustion,
break, return, target-binding fault or body fault. A nested loop restores
its enclosing guard, not just an empty stack. This proof composes with the
existing expression, suite, and module correspondence; a failing module
still does not publish.

Only the loop/comprehension acquisition path is extended. Unpacking a set
itself, positional spread, list extension, and other iterable builtins
remain unsupported. Wider keys, other set operators, and cycle text are not added.
The opt-in still affects only stock `set` name resolution.
[Iteration rules](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean) · [Same-source Go oracle](../../../scripts/starlark/unicode/README.md#bounded-set-iteration)

### Bound `set.add`

`target.add` binds the set address without inspecting its current members.
A saved method and other aliases see the same cell; exporting the method
also freezes its receiver. The opt-in flag still only gates resolution of
the stock `set` name. `.add` on a non-set receiver is a missing attribute;
the checked set method surface is `add`, `discard`, `remove`, `clear`, `pop`,
`union`, `intersection`, `difference`, `symmetric_difference`, `issuperset`,
`issubset`, and `update`.

The ordinary call path evaluates the callee and then the admitted arguments
and spreads. Their faults win over builtin checks. `add` rejects keywords,
then requires exactly one positional value. On that reached state it
checks cell kind, frozen status and active iteration, in that order,
before key validation, even for an equal existing key. The positional key
uses the constructor's scalar profile. Lists, dictionaries, sets and ranges
are unhashable; strings, tuples, functions, methods and other non-scalars
are outside the profile, even when Go would accept them.

The edit checks the entire ordered snapshot up to 1,024 members. A duplicate
returns `None` without writing, preserving the representative (including
`1.0` or `-0.0`) and its position, even at exactly 1,024 members. A fresh
member appends at the same address if there is room; otherwise it faults
with `.setWorkLimit`. No fault writes or rolls back earlier receiver or
argument effects. This is a per-edit member bound, not a Go bound or a
bound on exact scalar arithmetic. No set unpack/spread or other iterable
path is widened.

At the Go pin, `Set.Attr` selects `add` from `setMethods` and binds the
actual receiver. After argument normalization, `set_add` checks mutability
before `Has`, returns `None` on a hit without calling `Insert`, and otherwise
inserts `None` as the payload, appending on the insertion chain. The runtime
uses the ordered projection and shared scalar codes, not reconstructed
buckets. `planAdd_related` connects the duplicate and fresh cases below the
cap to detached scalar storage. `adds_iff` covers exact outcomes and full
reached state; `addAt_append_alias` identifies the sole updated cell and
proves the frame and bound. The existing builtin, expression and module
correspondences account for argument effects and module nonpublication.

[Go method table and binding](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L143-L165) · [Go `set_add`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2190-L2213) · [Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Add/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setadd)

### Bound `set.discard`

`target.discard` binds the receiver address, just like `set.add`. Ordinary
callee and argument evaluation and admitted spreads happen first. The
method rejects keywords, then requires one positional value. At the reached
receiver it checks kind, frozen state, and active iteration, in that order,
before the query or any stored key, even for an absent key.

The pinned Go method is in `setMethods`. It checks mutability with the
verb `delete from`, then calls `Has` (hashing even on an empty set). A
miss returns `None` without calling `Delete`. A hit calls `Delete`, which
unlinks only the matched row from the insertion chain, then returns `None`.
[Pinned method](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2289-L2311) · [Pinned deletion and guard](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L285-L340)

The checked path uses the same scalar codes and 1,024-member whole-snapshot
validation as membership. Later malformed members still fault after an early
hit; key 1,025 is not read. A hit removes the original equal-code member,
leaving the prefix and suffix unchanged and updating only the same heap
address. A miss returns `None` with no write, including at capacity.
Re-adding a removed key appends a new representative at the tail. No fault
writes or rolls back earlier callee or argument effects. Lists, dictionaries,
sets and ranges remain unhashable; other non-scalar keys are explicitly
outside the checked profile. The bound is not a Go limit.

`planDiscard_removes_one` proves the exact survivor order and the deleted
representative. `planDiscard_contains` composes with the existing scalar
lookup agreement; `discards_iff`, `discardAt_absent`, and
`discardAt_remove_alias` give the reached-state agreement and frame. Both
methods share the guarded snapshot edit. This does not expose buckets,
introduce other set operators, or admit new iterable consumers.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Discard/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setdiscard)

### Bound `set.remove`

The same bound `.remove` selector still dispatches to list removal on lists;
on sets it retains the reached receiver address and uses `discard`'s scalar
validation, ordered deletion, and guarded commit. After ordinary callee and
argument evaluation and admitted spread expansion, reject keywords, then
require exactly one positional value. Typed receiver, frozen and active
iteration checks precede the scalar query and full snapshot validation.
A hit writes the same successor as `discard` and returns `None`. A validated
miss raises `.setRemoveMissing` without writing. Every earlier fault is
preserved, with no rollback of already reached effects.

Go registers `remove` in `setMethods`; unlike `discard`, it calls `Delete`
directly. Go wraps all delete errors with the method name. A miss reports
exactly `remove: missing key`, without rendering or quoting the key of any
scalar kind. The checked error accordingly has no key payload and is distinct
from the dictionary missing-key error. Go checks frozen then active before
checking for an uninitialized table; on a *never-populated* table it can
report a miss without hashing the query. This shortcut does not affect
admitted scalar queries. Checked snapshots do not track bucket history and
still refuse out-of-profile queries on all cells. For example, with a list
key, `set().remove([])` is a Go miss but a checked unhashable-key fault;
a set drained after insertion still hashes and reports the list fault in Go.
[Pinned method table](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L143-L165) · [Pinned `set_remove`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2329-L2341) · [Pinned deletion and guard](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L285-L340)

`removes_iff` gives the exact checked result and reached state.
`removeAt_hit_alias` reuses the discard frame and proves the 1,024-member
bound and same-cell update. `removeAt_preserves_discard_fault` and
`removeAt_missing` separate all earlier faults from a validated miss.
Stock constructor options and admitted key families are unchanged.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Remove/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setremove)

### Bound `set.clear`

The `.clear` selector still dispatches to the existing list and dictionary
methods on those receivers. On a set it binds the actual address, so aliases
and saved methods share the same reached cell. After ordinary callee and
argument evaluation and admitted spread expansion, reject keywords, then
require zero positional values. These checks apply even to an empty set.

The pinned Go wrapper then checks `Len()`: a bound call on an empty set
returns `None` without checking mutability, even if empty and frozen or
actively iterated. This is not the contract of Go's host `Set.Clear`.
For nonempty sets, Go checks frozen before active iteration, then clears
in place and returns `None`.
[Pinned method](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2214-L2225) · [Guard and clear](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L330-L354)

The checked method first reads the typed receiver. An empty snapshot is a
no-op with the exact same state, independent of the guards. A nonempty
snapshot takes the ordinary frozen/active guard path, then validates at most
1,024 scalar members before replacing only that cell with an empty set.
It refuses malformed or larger host snapshots even though Go can clear its
wider tables without inspecting keys. This is a checked profile bound, not a
Go bucket or timing bound. Every fault preserves the reached state, including
effects from the receiver and arguments. Clearing again is a no-op; iteration,
membership, rendering and subsequent additions see the surviving address
and start from an empty member sequence.

Go resets bucket contents (including overflow links), the insertion chain,
and the length; the initialized primary allocation is retained. The checked
heap does not expose bucket allocation or history. One observable difference
outside the scalar profile is Go's `remove([])` after clearing a once-populated
table (hash fault) versus clearing a virgin table (miss); both remain explicit
unhashable-key refusals in the checked profile. No key, constructor, or
iterable boundary is widened.

`clears_iff` gives exact outcome and state agreement; `clearAt_empty` and
`clearAt_nonempty_alias` establish empty success, same-cell replacement,
frame and idempotence. The guard rules and call correspondence establish
priority and argument effect preservation.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Clear/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setclear)

### Bound `set.pop`

`.pop` on a set binds its actual address, without changing list or dictionary
`.pop`. After ordinary callee and argument evaluation and admitted spread
expansion, it rejects keywords, then requires zero positional values. The
pinned Go method reads the insertion chain's head (`ht.first`), not a hash
bucket. A missing head gives `pop: empty set` before any mutation check,
even when frozen or actively iterated. A present head goes through
`Set.Delete`, which checks frozen before active iteration, then hashes and
compares the stored key to unlink it. The wrapper returns the original head,
not the dictionary payload, canonical key, or a newly chosen representative.
[Pinned method](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2312-L2327) · [Head, delete and guards](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L270-L340)

The checked method first reads a typed receiver (bad address or kind is not
emptiness). For a live nonempty set it applies the existing guarded edit,
validates the entire snapshot of at most 1,024 scalar members, and replaces
only that cell with its original tail. `planPop_discards_head` relates the
tail to checked deletion of the validated first member without a second
lookup. The result is the stored `Value`, preserving e.g. float `1.0` over
an equal later `1`, signed zero and NaN payloads. Repeated pop, iteration,
text and later insertion observe the exact surviving sequence at the same
address. `pops_iff`, `popAt_empty`, `popAt_nonempty_alias`, and
`popAt_error_preserves` establish exact outcomes, frame and fault behavior.
The call and module agreement preserve earlier effects without publishing
a failed module. Go can pop wider host sets; malformed or oversized checked
snapshots refuse without returning a value or editing the cell. This is
not a physical bucket equivalence or a language-wide ordering guarantee.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Pop/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setpop)

### Bound `set.union`

The pinned `set_union` clones the receiver in insertion order, then calls
`setUpdate` on the clone. It rejects keywords with `union: does not accept
keyword arguments`, then visits each positional operand in order, requiring
an iterable and retiring its iterator even if insertion fails. Zero operands
is a plain copy. The clone is not returned or otherwise published on failure.
[Pinned wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2358-L2366) · [Clone](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1304-L1329) · [Update](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2474-L2493)

The checked selector binds only a set. Ordinary callee and argument effects
and admitted spreads complete before any builtin checks. Reject keywords,
then require zero or one positional value. The latter is a checked arity
bound, not a Go diagnostic. In the reached heap, read and scan the receiver
before the optional operand. That operand must be exactly a set reference;
other Go iterables are not admitted. Neither set is mutated or acquired as
an iterator in the checked implementation, so frozen and actively iterated
sets are allowed and no caller guard is added or retired. Go does acquire
and release a temporary iterator on the right, with no lasting guard change
in this slice.

Detached ordered storage scans at most 1,024 members from each input, and
success is limited to 1,024 distinct result members. An equal later key
keeps its first stored representative and position; a fresh key appends its
actual value. A full set can self-union. Success appends exactly one fresh
mutable cell, including zero operands, self-union, and frozen inputs. Earlier
operand effects persist on fault; refusal adds no cell and edits nothing.
`put_union_keys`, `scansUnion_input_bound`, `unions_iff`, and
`unionAt_fresh_frame` certify those properties. No set operators, other
iterable consumers, key families, or default provisioning are added.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Union/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setunion)

### Bound `set.intersection`

The pinned method rejects keywords, then requires exactly one positional
argument, then requires an iterable. It acquires the operand's iterator,
queries the receiver for each yielded value, and inserts the **yielded value**
on a hit. The result therefore follows the **operand's** insertion order and
uses the operand's stored representatives, not the receiver's. For example,
`set([1.0, -0.0, 7]).intersection(set([7, 0, 1]))` gives `set([7, 0, 1])`;
reversing the call gives `set([1.0, -0.0, 7])`. Go retires the temporary
iterator after success or fault and never returns a partially built result.
[Pinned wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2243-L2257) · [Pinned loop](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1366-L1382)

The checked call uses normal callee/operand/spread evaluation and the same
keyword/arity priority. It then requires one exact reached set reference,
checks its cell before the receiver's, validates the receiver codes, and
walks the operand in order. Both scalar snapshots are bounded at 1,024
members, even for no hits; this is a checked limit, not a Go limit. Lookup
uses codes only for matching. `SelectsHits` retains the original operand
values, and the detached ordered collector keeps the first matching
representative and its order. The result is bounded by the input and is
appended as one fresh mutable cell, even for empty, aliased, frozen or
actively iterated inputs. Neither input is mutated. The checked call takes
no language iterator and preserves the caller's guard stack exactly.
`intersections_iff` proves exact agreement; `intersectionAt_error_preserves`
shows a refusal does not allocate or edit anything. Caller effects that
already happened are retained, and no module is published on a fault.
No wider keys, iterable consumers, set operators, or default provisioning
are admitted.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Intersection/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setintersection)

### Bound `set.difference`

After normal callee and argument/spread evaluation, the pinned bound method
rejects keywords, requires exactly one positional argument, then checks
iterable type. It acquires that operand's iterator, clones the receiver in
insertion order, and deletes each yielded key from the private clone, with
`Done` deferred on success or failure. Unlike `intersection`, this keeps
**the receiver's** surviving values and order. An equal differently typed
key removes the stored value; it never replaces any representative. The
result is fresh and mutable even with an empty or aliased operand, or with
frozen or actively iterated inputs.
[Pinned wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2227-L2241) · [Clone and delete loop](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1304-L1343)

Go's delete skips hashing on an uninitialized clone. A receiver that is
already empty (virgin or previously cleared) clones to such a table. But a
clone that starts nonempty and is drained by this call retains table storage
and still hashes later items. Thus `set().difference([[]])` succeeds, while
`set([1]).difference([1, []])` faults. These are wider iterable controls, not
part of the checked set-only profile.

The checked method requires one exact reached set reference. It checks the
operand's typed cell, then the receiver's, then validates the receiver and
operand snapshots in that order. Both are capped at 1,024 scalar members,
even if nothing can survive. The result is the stable subsequence of original
receiver values whose codes are absent from the operand. The detached ordered
collector preserves the first surviving representative; only success appends
one new mutable cell, leaving both operands and the exact caller frame
untouched. No checked iterator is acquired. `keepsAbsent_iff` and
`differences_iff` certify both stages and the exact reached outcome; refusal
allocates nothing and keeps prior operand effects without publication. This
adds no zero-argument case, other iterable support, operator, key family, or
default provisioning.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/Difference/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setdifference)

### Bound `set.symmetric_difference`

After normal callee and argument/spread evaluation, the pinned method
rejects keywords, requires exactly one positional argument, then checks
iterable type. It acquires the operand iterator and defers its cleanup,
clones the receiver in insertion order, then toggles each yielded key:
delete an existing equal key or append the actual yielded value on a miss.
With a set operand there is one visit per key. Receiver-only survivors keep
receiver order and representations, followed by operand-only values in
operand order and representations. Equal keys, even with different stored
representations, disappear from both sides. Reversal can change order, and
self-difference yields a fresh mutable empty set.
[Pinned wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2343-L2356) · [Pinned toggle](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1384-L1397)

The checked method requires an exact reached set, checks its typed cell
before the receiver's, and validates the receiver and operand scalar
snapshots in that order (at most 1,024 members each). It selects the two
stable disjoint subsequences by scalar code, then uses detached ordered
collection. It refuses a distinct **final** result over 1,024 members, not
an intermediate toggle count or the sum of both input lengths. Success
appends exactly one fresh mutable set, even with empty, frozen, aliased,
or actively iterated inputs. Failure appends nothing. Neither operand nor
the caller's iterator stack is changed, and earlier call-operand effects
are retained on failure without module publication. `symmetricDifferences_iff`
proves exact operational and denotational agreement.

Go's wider iterable toggles are not admitted: repeated list keys can delete
then reinsert with new position and representation. On an initially empty
clone, `Delete` skips hashing; the wrapper's loop ignores the ensuing insert
error, whose insertion attempt initializes the table. Thus one unhashable
list item can be skipped, but the next such item faults on deletion. These
are differential controls only. No operators, other iterable access, key
families, or default provisioning are added.
[Rules and proof](../../../Silmaril/Languages/Starlark/Lists/GoSet/SymmetricDifference/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setsymmetric_difference)

### Bound `set.issuperset`

The pinned `Set: true` [method table](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L143-L157)
does not expose `isdisjoint`; the checked selector remains absent too.
The checked profile admits the two exposed Boolean inclusion methods.
After ordinary operand/spread evaluation, the [Go wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2274-L2287)
rejects keywords, requires one positional argument, then checks iterable
shape. It acquires the right iterator and defers cleanup. The
[host scan](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1344-L1356)
checks each yielded key against the receiver and stops at the first miss
or lookup error. Empty right returns true; empty left still hashes the
first yielded key, if any. With a wider list, a miss before an unhashable
key hides the later fault; the reverse order need not do so.

Checked `issuperset` requires an exact reached set operand. It reads the
operand cell before the receiver cell, validates all receiver codes before
all operand codes, and caps each snapshot at 1,024 members. Only then does
it test inclusion of the right codes in the left, stopping at the first
miss. Full snapshot validation is checked policy, not Go behavior on
wider iterables: a bad later key in a host-built cell is refused even
after a would-be miss, and an oversized receiver is refused even for an
empty operand. Equivalence is the existing scalar code equivalence;
no representative is rebuilt or changed. The Boolean result has no
allocation, mutation, or checked iterator acquisition. Both success and
failure preserve the full reached state, including effects of evaluating
the operands; a failed module does not publish.
[Rules and proofs](../../../Silmaril/Languages/Starlark/Lists/GoSet/Superset/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setissuperset)

### Bound `set.issubset`

The pinned [wrapper](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2259-L2272)
uses the same call priority as `issuperset`: after ordinary callee and
operand/spread effects, reject keywords, require exactly one positional
argument, then check `Iterable`. It acquires and defers cleanup of the
operand iterator. The [count scan](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L205-L251)
hashes yielded operand keys and compares them against stored receiver keys
in that order. It counts distinct matched receiver entries with temporary
bitsets; a miss does not stop the scan and duplicate matches do not advance
coverage. It scans all same-hash entries in the bucket chain, not just up
to the first hit. Exhaustion returns false unless every receiver entry was
covered. In `Next(&key) && count != len`, `Next` runs first: full coverage
can pull one more item without hashing or comparing it. A virgin receiver
skips all pulls; a cleared initialized receiver can pull once but does not
hash. Both return true for an empty receiver, with cleanup in either case.

These behaviors are observable with wider operands. For example,
`set([1]).issubset([88, []])` reaches a list hash fault, whereas `issuperset`
on those same inputs returns false at `88`. With `[88, 1.0, []]`, `issubset`
returns true after coverage without hashing the final list.

The checked method requires one exact reached set. It reads the typed
operand before the receiver, then validates receiver and operand snapshots
in that order, each capped at 1,024 members. It reuses the scalar-code
inclusion test with the receiver codes as the keys to test, not the
`issuperset` call with its arguments flipped. Full validation is checked
policy even when the receiver is empty or a prefix would suffice for true
in Go. No allocation, mutation, or checked iterator acquisition occurs;
success and refusal preserve the full reached state and do not roll back
any operand effects. Wider iterable operands are not admitted.
[Rules and proofs](../../../Silmaril/Languages/Starlark/Lists/GoSet/Subset/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setissubset)

### Bound `set.update`

Unlike `union`, [Go `update`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2367-L2373)
mutates its bound receiver and returns `None` on success. After ordinary
callee and operand/spread effects, [`setUpdate`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2474-L2493)
rejects keywords, then tests each argument for `Iterable` when reached.
There is no Go arity cap: a later operand type, hash, or guard fault can
leave earlier insertions visible. Each operand iterator is retired even
on failure. Zero operands, or an operand yielding no key, make no
insertion attempt and therefore do not check the receiver's write guard.

On each yielded key, [`Insert`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/hashtable.go#L78-L151)
checks frozen before active iteration, both before hashing or detecting a
duplicate. A nonempty mutable self-update therefore fails on its first
key: acquiring the operand iterator has already guarded the receiver. A
frozen nonempty self-update reports frozen instead; empty self-update
succeeds. A distinct active or frozen operand can be read. Duplicates
retain the original stored key and position; new keys append in operand
order as their actual yielded values.

The checked method admits zero or one exact reached set. A zero call is
a no-op. With one argument it checks shape and reads the operand cell;
an empty operand returns `None` without a receiver guard. For a nonempty
operand it models the temporary self guard without editing the caller's
iterator stack. The distinct case uses the ordinary guarded receiver
edit. After the guard, checked policy validates the receiver then operand
snapshots (at most 1,024 each), selects and collects missing operand keys
in order, and caps the final receiver at 1,024. Only a complete nonempty
suffix changes the original receiver cell; a duplicate-only plan does
not write. There is no allocation, operand mutation or frame change.
All checked refusals leave the reached state as is, preserving earlier
call-operand effects. Atomic checked snapshot/cap refusal is not a claim
about Go's partial writes on wider calls. No new iterable consumers,
operators, key families or default provisioning are admitted.
[Rules and proofs](../../../Silmaril/Languages/Starlark/Lists/GoSet/Update/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#bound-setupdate)

### Ordinary set subtraction (`left - right`)

The pinned `Set: true` [bound table](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L143-L157)
is covered by the 12 checked method slices above. `difference_update`,
`intersection_update`, `symmetric_difference_update`, and `isdisjoint`
are not in the table and remain absent. Scalar `in` and `not in` already
use checked snapshots.

The pinned [binary `-` branch](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L819-L850)
accepts two exact sets, not the iterable accepted by the bound method.
The left expression runs before the right; both must return before
binary dispatch, so a right-hand fault precedes the type check and a
right-hand effect can change the reached left snapshot. Go iterates the
right operand with deferred cleanup, clones the left, then deletes equal
keys in the clone. It never guards either operand for a write. The result
is fresh and mutable even with frozen or actively iterated inputs, and
self-subtraction returns a fresh empty set. Surviving left keys retain
their original representatives and order.

The checked exact-set branch reuses the bound difference plan and its
independent operational judgment *after* operand evaluation and type
dispatch. It reads the right typed cell before the left, validates the
left then the right scalar snapshot (1,024 members each), and allocates
exactly one fresh unfrozen cell on success. Refusal allocates nothing and
preserves the reached state, including operand effects. The checked
operation does not acquire a language iterator. Caps and malformed host
cells are checked-only; they do not describe Go table errors. Mixed
operands keep the ordinary binary type rejection. Numeric subtraction
and default provisioning are unchanged.
[Operator correspondence](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#ordinary-set-subtraction)

### Ordinary set union (`left | right`)

The pinned [binary `|` branch](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1049-L1068)
keeps the integer and dictionary cases separate and requires two exact
sets for set union. The left expression runs before the right; a fault
in either operand preempts type dispatch. Go acquires the right iterator,
then [`Set.Union`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1304-L1321)
clones the left in insertion order and inserts the yielded right keys.
Equal keys keep their left representative and position; unseen keys append
in right order as yielded. The right iterator is retired on exit. The
bound `union` method has a different wrapper (clone before argument checks
and acquisition), but on one already reached exact set, it has the same
ordered fresh result and leaves both inputs unchanged. Frozen, active and
aliased inputs all work because only the fresh clone is written.

The checked exact-set operator reuses the one-set union plan and independent
`Unions` judgment after dispatch. It types and scans the reached left
snapshot before looking up the right cell, then scans the right snapshot.
Each input is capped at 1,024 members; the distinct final result is capped
at 1,024 too, so full self-union still succeeds. Success appends exactly
one unfrozen cell without changing either input or the caller's frame.
Refusal appends nothing and preserves earlier operand effects. There is
no checked iterator acquisition. The caps and malformed snapshot errors
are checked-only; integer and dictionary dispatch, mixed-type refusal,
other operators, keys and default provisioning are unchanged.
[Operator correspondence](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#ordinary-set-union)

### Ordinary set intersection (`left & right`)

Pinned [binary `&`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1069-L1081)
dispatches to integer AND or to `Set.Intersection` on two exact sets. The
operator and the bound method both acquire the right iterator and defer
its retirement. [`Set.Intersection`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1366-L1381)
tests each yielded key against the left set and inserts the **right-hand**
value on a hit, in right-hand order. For example, `set([1.0, -0.0]) &
set([0, 1])` retains `[0, 1]`; reversing the operands retains
`[1.0, -0.0]`. Neither input is edited, even if frozen, actively iterated,
or aliased. Mixed types still fault after both operands run, left to right.

The checked branch reuses the independent intersection rules and planner
only after ordinary exact-set dispatch. It reads the right cell before the
left, validates the left snapshot, then checks every right key, including
misses. Each snapshot is capped at 1,024 members, which also bounds the
result. There is no checked iterator acquisition: success appends one
unfrozen set cell and preserves the frame; a fault adds no cell and keeps
all reached operand effects. Integer `&`, other operators, keys, iterables
and default provisioning are unchanged.
[Operator correspondence](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#ordinary-set-intersection)

### Ordinary set symmetric difference (`left ^ right`)

Pinned [binary `^`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1083-L1096)
keeps integer XOR separate and requires two exact sets for symmetric
difference. Both operand expressions run left to right before dispatch.
Like the bound method on a set, the operator acquires the right iterator,
[clones the left and toggles each yielded key](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1384-L1399),
and retires the iterator on exit. With unique scalar keys on each side,
shared keys cancel (including equal int/float values and signed zeros).
The result retains left-only values in left order and then right-only
values in right order. Reversing operands swaps these two subsequences.
Self-XOR returns a fresh empty set.

The checked operator reuses the exact-set symmetric-difference plan and
its independent rules. It reads the right cell before the left, then
validates the left and right snapshots in that order. Each input and the
distinct final result are independently capped at 1,024; a transient Go
clone size of 1,025 is not a checked refusal if the final plan fits.
Success adds just one unfrozen cell without changing either operand or
the caller's frame, even with frozen or active inputs. Refusal adds no
result and preserves earlier operand effects. Integer XOR, other operators,
keys, iterables and default provisioning are unchanged.
[Operator correspondence](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#ordinary-set-symmetric-difference)

### Named set union assignment (`name |= right`)

Pinned Go compiles a named augmented target as load, RHS, `INPLACE_PIPE`,
then store. [Only dictionary pairs mutate in `INPLACE_PIPE`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L245-L272).
Exact set pairs fall back to ordinary binary union: clone the saved old
left set in its reached state, retain its representatives, and append
unseen right values. The final store rebinds the name to a fresh set. Old
aliases keep the old set, including for self-union, and frozen or active
operands do not prevent rebinding. Integer `|=` and in-place dictionary
`|=` still use their existing branches. A target-load fault skips the RHS;
a RHS fault precedes the operation; a mixed pair faults without a store.

For existing local named targets, the checked branch runs the same bounded union plan on two reached sets, then performs
only the ordinary lexical write. A local stored in an owned binding cell
writes that cell; neither operand cell is edited. Faults
leave the reached RHS state intact. Each snapshot and the final result cap
at 1,024. A staged indexed store's temporary name remains excluded from
this lexical route.
[Exact continuation and frame](../../../Silmaril/Languages/Starlark/Functions/NamedAugment/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#named-set-union-assignment)

### Direct list-indexed set union assignment (`list[index] |= right`)

The pin evaluates the receiver and index once, duplicates those values,
reads the old slot, evaluates the RHS, computes ordinary set union, then
attempts `SETINDEX`. Replacing the source binding or the slot on the RHS
cannot replace the saved receiver or old set. Mutations to either operand
set are visible to union. Write-back reuses the raw index and normalizes it
against the reached list length, so RHS growth can change where `-1` writes
and shrinkage can make an initially valid index invalid.

For two exact sets, the direct checked list route uses the certified union
plan (each input and final result independently capped at 1,024). The plan
preserves original representatives. Refusal allocates nothing and skips the
store. A successful union appends one fresh mutable cell before attempting
write-back. Invalid index precedes the frozen/active store guards. If the
store fails, the checked state retains the fresh cell and all earlier effects;
this retention is a checked-heap fact, not an observation of Go's garbage
collector. A successful write changes only the selected list slot in addition
to allocating the union; it does not edit either operand.

[Continuation correspondence](../../../Silmaril/Languages/Starlark/Functions/IndexedAugment/Thms.lean) · [Write-back and fault frame](../../../Silmaril/Languages/Starlark/Functions/AugmentedSequence/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#direct-list-indexed-set-union-assignment)

### Named set subtraction (`name -= right`)

The pinned [compiler](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1112-L1166)
loads the name before the RHS, then emits ordinary binary subtraction and
stores its result. There is no in-place subtraction branch. On two
exact sets, the ordinary difference clones the reached left set, removes
equal right keys from the clone, and preserves the left survivors' order
and stored values. The store rebinds only the name; old aliases keep the
original set, even for self-subtraction or frozen or active inputs.

For an existing local named target, the checked continuation uses the
same independent difference rules and plan on the RHS's reached state.
Both snapshots have a 1,024-member cap; the result is bounded by the left
snapshot. Success appends one unfrozen cell and performs the lexical
write. A target-load fault skips the RHS, a RHS fault skips the operation,
and refusal leaves the whole reached state unchanged without storing.
Numeric and mixed-type dispatch, other operators, keys, iterables and
default provisioning are unchanged.
[Exact continuation and frame](../../../Silmaril/Languages/Starlark/Functions/NamedAugment/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#named-set-subtraction)

### Named set intersection (`name &= right`)

Pinned Go loads the local before evaluating the RHS, then runs ordinary
binary `&` and stores the result. The exact-set branch iterates the
reached right operand, tests each key against the reached left, and inserts
matching **right-hand values in right-hand order** into a fresh set.
The store rebinds the name rather than mutating the original. Old aliases
still refer to the original set, including for self-intersection; frozen
and actively iterated inputs are valid. Integer `&=` is unchanged.

The checked local named-target continuation uses the same intersection
plan and independent rules as ordinary `&`. It takes the RHS's reached
state, reads the right typed cell before the left, then validates left
before right. Each snapshot is capped at 1,024 members, including misses.
Success appends one unfrozen cell and performs only the lexical store.
Failure leaves the whole reached state intact, without allocation or
store. This lexical rule does not extend to comprehension-staged stores.
[Exact continuation and frame](../../../Silmaril/Languages/Starlark/Functions/NamedAugment/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#named-set-intersection)

### Named set symmetric difference (`name ^= right`)

Pinned Go loads the old local, evaluates the RHS, runs ordinary binary
`^`, then stores its result. On exact sets it clones the reached left and
toggles each reached right key. Equal values cancel, including int/float
aliases and signed zeros. The result keeps original left-only members in
left order, followed by original right-only members in right order. The
store rebinds the name to a fresh result; old aliases still see the original
set even on self-XOR. Frozen and active inputs work without mutation.
Integer `^=` and mixed-type dispatch are unchanged.

The checked route uses the certified symmetric difference plan and
independent rules in the RHS's reached state. It bounds each snapshot and
the distinct final result at 1,024; transient Go clone size is not the final
cap. Success appends one mutable result and performs only the ordinary
lexical store. Refusal appends nothing, skips the store, and preserves the
reached state. This lexical rule does not extend to comprehension-staged
stores.
[Exact continuation and frame](../../../Silmaril/Languages/Starlark/Functions/NamedAugment/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#named-set-symmetric-difference)

### Direct list-indexed set difference, intersection and symmetric difference

Direct list-indexed `-=`, `&=`, and `^=` on two exact sets reuse the
[union assignment staging and write-back](#direct-list-indexed-set-union-assignment-listindex--right).
The pin runs the ordinary binary operation between the RHS and `SETINDEX`.
The operation sees both reached set cells, not a fresh read of the target
slot. Difference keeps original left survivors in left order;
intersection keeps matching right representatives in right order;
symmetric difference keeps left-only followed by right-only originals in
their respective orders. Equal keys include signed-zero and int/float
aliases, and neither old set is edited by the operation.

Each snapshot is independently capped at 1,024. Difference and intersection
are bounded by their source snapshots; symmetric difference also caps the
final distinct result, not the intermediate clone size. A plan refusal skips
allocation and store. A successful plan allocates before normalizing the
saved raw index against the reached list length and checking store guards.
A failed store retains the fresh set and all earlier effects in the checked
heap. Integer and other non-set paths are unchanged; no keys, iterables
or default provisioning are widened.
[Shared exact-state law](../../../Silmaril/Languages/Starlark/Functions/IndexedAugment/Thms.lean) · [Per-operator oracle](../../../scripts/starlark/unicode/README.md#direct-list-indexed-set-difference-intersection-and-symmetric-difference)

### Direct dictionary-slot set augmentation

For direct `table[key] op= rhs` with exact sets and `|=`, `-=`, `&=`, or
`^=`, evaluate the dictionary and key once and read the old value before
RHS evaluation. Missing and invalid keys fail at this read; neither runs
the RHS. The set operation uses the saved old set and the RHS set in the
reached heap, not a fresh lookup of the row. `|=` on two sets takes the
ordinary union branch, not the mutating dictionary-pair branch.

On a valid plan, append one fresh set and attempt the ordinary dictionary
store with the saved key. If an equal key is present, its reached row
keeps its key object and position. If the RHS removed the row, the saved
key is appended at the tail. For example, an integer `1` can replace a
row whose stored key is `1.0`; after removal the same write appends `1`.
The final store checks frozen, then active, before key validation. A
refused plan appends nothing; a refused store retains the fresh set and
all previous effects in the checked heap. Other dictionary rows, operand
set objects, and old aliases are not changed by the augmentation.

This reuses the existing dictionary key profile and ordered writes, and
adds no iterable or default builtin. Direct list and non-set paths are
unchanged by the dictionary extension.
[Exact dictionary continuation](../../../Silmaril/Languages/Starlark/Functions/IndexedAugment/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#direct-dictionary-slot-set-augmentation)

### Comprehension-staged indexed set augmentation

The existing comprehension-bearing receiver, index and RHS placements
also support `|=`, `-=`, `&=`, and `^=` on exact sets in list or dictionary
slots. The same stages evaluate the receiver and raw index or key once,
read the old slot, and evaluate the RHS. The final instruction reads the
four saved values without reloading the slot. It uses the same independent
set rules and ordinary indexed store as the direct route. For example, a
yield expression can change the old set, replace the slot, or shrink the
list; the operation sees the mutated old set and the store can still fail.

A comprehension or enclosing RHS error (including a set-constructor
limit) skips the operation and store. The stage restores the caller's
bindings and slot map, keeping the reached heap and iterator state after
the comprehension's own cleanup. If the plan succeeds but the store
fails, the checked heap still contains the fresh result. Ordinary integer
and mixed-type dispatch, key and iterable profiles, placements, and
default provisioning are unchanged.
[Exact evaluation order and RHS handoff](../../../Silmaril/Languages/Starlark/Functions/Comprehensions/Expression/Thms.lean) · [Same-source oracle](../../../scripts/starlark/unicode/README.md#comprehension-staged-indexed-set-augmentation)

### Ordered set text

Stock `str` and `repr`, percent `%s`/`%r`, and brace default/`!s`/`!r`
all use the same reached-heap plan for set values, including sets nested
inside lists, tuples, or dictionary values. The set visit emits `set([`,
then recursively renders the stored representatives in order, then emits
`])`. No key is recanonicalized or rehashed. For example, a set built from
`[1.0, 1, -0.0, 0]` renders as `set([1.0, -0.0])`. Members use ordinary
nested quoting and spelling. Sets, like tuples, retain the incoming path;
existing list and dictionary cycle faults and sibling alias handling are
unchanged. The constructor cannot make cyclic set members; a malformed
host self-reference is bounded by depth, not by a Go cycle placeholder.

`setRuns_iff` ties the independent traversal to the exact stored member
sequence. The allocator stores the ordered representatives certified by the
storage rules; read-only rendering never replaces them. A set counts as one
container against the existing 64-container branch depth; the synthetic
`[` in its spelling is not another heap node. Traversal tasks and quoted
input bytes have the existing 262,144 allowances, and packing applies the
65,536-byte cap to the final output, not individual fields. Scanning and
operand effects retain their existing order. These bounds are checked-profile
limits, not Go behavior. Set mutation, language iteration, operators and
Go cycle placeholders are not part of this slice.
[Plan and state theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Aggregate/Thms.lean) · [Whole-set source controls](../../../scripts/starlark/unicode/README.md#ordered-set-text)

### Aggregate interpolation fields

Go percent `%s`/`%r` and brace default/`!s`/`!r` use the same recursive
writer. The checked scanners select and validate fields in their original
order, then plan the selected value against the reached heap. Each
aggregate field starts a fresh ancestor path, with the same depth and
traversal-task allowance as stock rendering. A reached cycle, bad cell,
unsupported leaf, or traversal exhaustion faults at that field.

A successful field contributes fragments, not a packed string. The
262,144-byte quoted-input allowance is shared across aggregate field
occurrences and checked only after a successful scan, before measuring
quotes. Top-level scalar fields do not use this new allowance. The
65,536-byte output cap applies once to the exact complete byte count,
including literals and scalar fields. Neither size check can mask a later
semantic field fault or the percent surplus-argument check. These limits
are checked-profile bounds, not Go behavior. `print` and string `%=` are
not added here.
[Fragment rules](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Fragments/Thms.lean) · [Percent agreement](../../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean) · [Brace agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringFormat/Thms.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#aggregate-interpolation-fields)

## String percent formatting

The written interpolation grammar uses a single conversion byte after
`%` and treats adjacent `%%` as a literal percent without consuming
an operand. A tuple on the right supplies its immediate fields in order.
Every other value supplies one positional argument. To use a tuple as a
single conversion argument, the source must wrap it in a singleton tuple.
The inner tuple then reaches the [aggregate text rule](#aggregate-interpolation-fields)
for `%s` or `%r`.
[Pinned interpolation spec][spec-percent] · [Pinned Go parser][go-percent]

Ordinary `%` with a text or raw Starlark string on the left uses the
same checked rendering pieces as `format`. `%s` copies string bytes
and uses the common integer, Boolean, `None`, and float spellings. `%r`
shares those scalar spellings and quotes Starlark strings, including malformed bytes. The integer forms
`%d`, `%i`, `%o`, `%x`, and `%X` use exact signed integer
spellings without prefixes. They accept integers and truncate finite
binary64 values toward zero. Booleans fault in those forms. The `%f`, `%F`,
`%e`, `%E`, `%g`, and `%G` fields follow the pinned Go behavior described
below. The written format grammar uses a single conversion
letter, not flags, width, or padding specifiers. Pinned Go likewise
supports no precision, width, flag, or length syntax: at a reached field
it reports the first such byte as an unknown conversion (for example,
`%.2g` faults on `.`), after positional availability or named lookup.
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
[Interpolation rules and proof](../../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean) · [Operator agreement](../../../Silmaril/Languages/Starlark/Lists/Thms.lean)

The same-source CPython controls distinguish padding and sign flags,
Boolean numeric formatting, single-quote repr, named `%`, and the
precedence of incomplete format text on an exhausted operand. Pinned
Go and CPython can return the 65,540-byte result that reaches the checked
cap. Raw-fragment source controls compare byte output with pinned Go.
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/PercentFormatChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#string-percent-formatting)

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
[Pinned Go parser][go-percent] · [Pinned integer conversion][go-int-float] · [Exact rounding and text rules](../../../Silmaril/Languages/Starlark/Binary64/DecimalFormat/Thms.lean) · [Integer coercion](../../../Silmaril/Languages/Starlark/Binary64/Arithmetic/Thms.lean) · [Interpolation agreement](../../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

Same-source Go and CPython controls cover ties, signed zeros, subnormals,
carry, powers of ten, the largest finite value, integer overflow, and
reached effects. CPython formats `%F` numerically, uses uppercase special
spellings for it, omits the positive-infinity sign for `%f`, accepts
Booleans and raises on integer coercion overflow. A separate binary64
grid compares both fields against Go across all exponents, both signs,
and eight representative fractions.
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatDecimalChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#fixed-precision-float-fields)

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
[Scientific rules and agreement](../../../Silmaril/Languages/Starlark/Binary64/ScientificFormat/Thms.lean)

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
[Pinned Go parser][go-percent] · [Go integer conversion][go-int-float] · [Go exponent spelling][go-decimal-exponent] · [Source and oracle controls](../../../scripts/starlark/unicode/README.md#scientific-float-fields)

#### General float fields

`shortestDecimal?` takes stored bits and returns a sign and a normalized
coefficient/exponent pair for each finite value, including signed zero.
It returns `none` for either infinity or any NaN. Its exact rational
selection reuses the Numeric library's 1–17 digit search, not its CPython
text layout. For nonzero magnitudes the cell is bounded by neighboring
midpoints, with both endpoints included only for an even low bit. The
cell handles unequal spacing at powers of two and excludes the overflow
midpoint at maximum finite. Zero's cell starts at zero and includes the
tie with the least positive subnormal. The cell theorem works in both
directions against nearest-even conversion. The selected coefficient and
exponent round back via the checked source literal converter with the sign
reattached. The normalized result is globally shortest and nearest among
shortest round-trippers; equal-distance neighbors on the selected decimal
grid use the even coefficient **before** normalization.
[Selection and conversion proofs](../../../Silmaril/Languages/Starlark/Binary64/ShortestDecimal/Thms.lean) · [Decimal grid tie proof](../../../Silmaril/Numeric/Ieee754/DecimalTie.lean)

Pinned Starlark-Go routes `%g` and `%G` through the same `AsFloat` coercion
as the fixed-precision fields: integers round once to binary64 with
nearest-even ties and signed infinity at overflow; Booleans fault. It
intercepts specials and calls `strconv.FormatFloat` on finite operands
with precision `-1`. Go's Ryū path uses asymmetric
bounds at normal powers of two (except the smallest normal), parity to
admit exact binary endpoints, and decimal coefficient parity for exact
rounding ties. The multiprecision fallback has corresponding midpoint
and shortest-digit rules. This audit and the differential oracle are not
an equivalence proof for these Go algorithms.
[Go Ryū bounds and tie logic][go-ryu-shortest] · [Go multiprecision fallback][go-shortest-fallback]

Notation is a separate decision, made from the **selected** digits. The
checked layout uses scientific notation when `decimalPoint - 1 < -4` or
`decimalPoint - 1 ≥ 6`; otherwise it uses fixed notation. The scientific
significand has a point only if it has fractional digits. Its exponent
has an explicit sign, at least two digits, and `E` for `%G`. Fixed layout
inserts the point within the digits or pads the appropriate side with
zeros. It ends in `.0` when the unadorned fixed result would be integral,
including `0.0` and `-0.0`. Both cases spell the specials `+inf`, `-inf`,
and `nan`. The written spec describes compact, shortest notation but
does not fix these thresholds or special spellings.

Independent layout rules characterize each point placement and scientific
spelling. The Lean theorem equates them with the executable for all
encodings and both markers, using the exact selector above. The existing
percent agreement uses that result without changing dispatch priority,
operand effects, or the 65,536-byte cap. The oracle compares actual
checked formatter bytes against pinned Go, not just parsed decimal values.
[Pinned Starlark-Go renderer][go-float-display] · [Go notation][go-decimal-dispatch] · [Go exponent spelling][go-decimal-exponent] · [Layout and spelling proof](../../../Silmaril/Languages/Starlark/Binary64/GeneralFormat/Thms.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#general-float-fields)

#### Scalar float text

Pinned Go's `Float.String()` calls the same lowercase shortest formatter
as `%g`. `str(float)` and `repr(float)` use `Float.String()` directly;
percent `%s`/`%r` and `.format` default/`!s`/`!r` reach it via `writeValue`.
There is no spelling difference from `%g` for float operands: fixed integral
text ends in `.0` (including `0.0` and `-0.0`), the scientific thresholds
are exponent `< -4` or `≥ 6`, and specials are `+inf`, `-inf`, and `nan`.
`%G` alone uses an uppercase exponent marker. Unlike `%g`/`%G`, the scalar
routes do not coerce integer operands to binary64; they print the exact integer.
[Pinned float formatter][go-float-display] · [Pinned `writeValue`][go-write-value]

The checked paths share one scalar branch and the existing independent
`GeneralFloatText` rules. The `str`/`repr` call and the percent and `.format`
result/reached-state agreements still apply with these float rules. No
argument checks, first-fault priority, or output bounds changed. The
source oracle also checks Go's `print`: `writeValue` shares the same float
spelling, but keyword handling, separators and delivery through `Thread.Print`
are outside the checked builtin profile. [List and tuple text](#acyclic-list-and-tuple-text)
and [ordered dictionary text](#ordered-dictionary-text) also serve the
admitted interpolation fields; string `%=` remains outside.
[Renderer and state theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringRender/Thms.lean) · [Pinned print][go-print] · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#scalar-float-text)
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
[Truncation rules and proofs](../../../Silmaril/Languages/Starlark/Binary64/Truncation/Thms.lean) · [Interpolation agreement](../../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

Same-source controls cover signed fractions, subnormals, the signed-64-bit
boundary, the greatest finite binary64 value, named fields, and late
faults before the cap. CPython agrees on finite decimal truncation and
rejects floating operands in the octal and hex fields. A separate
32,768-encoding grid compares each exponent, both signs, and eight
fractions with pinned Go's actual coercion.
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatIntChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#float-operands-in-integer-percent-fields)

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
[Same-source character controls](../../../Silmaril/Languages/Starlark/Frontend/Module/PercentCharacterChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#percent-character-conversion)

The independent character rules distinguish encoded scalar prefixes
from malformed input. Agreement proves the exact result or fault and
bounds each successful piece to at most four bytes. Selection and
dictionary lookup run before conversion, and a reached character
fault takes precedence over subsequent fields and the total size
check. The shared renderer keeps the 65,536-byte preflight and preserves
the full reached state on either exit.
[Character and interpolation proofs](../../../Silmaril/Languages/Starlark/Lists/PercentFormat/Thms.lean)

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
[Cursor definition](../../../Silmaril/Languages/Starlark/Lists/Iteration/Defs.lean) · [Lean fixtures](../../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Pinned Go fixtures](../../../examples/starlark/builtins/check.go)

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
[Operational scan rules](../../../Silmaril/Languages/Starlark/Functions/Builtins/Operational/Defs.lean) · [Exact cursor and state theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Lean fixtures](../../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Go fixtures](../../../scripts/starlark/builtins/check.go)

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

## Integer conversion

Default `int(x[, base])` uses ordinary operand evaluation and expansion.
Both parameters can be named. Excess positionals fail first; keywords
are checked in received order for unknown or duplicate names, then `x`
is required. Conversion starts only after binding. An explicit base
(including `None`) with a non-string is rejected before type or numeric
conversion of either value.

With a string, omitted base means 10. An explicit base must be a
signed 32-bit Starlark integer (not a bool), then must be zero or in
2–36. The [pinned Go implementation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L549-L649)
checks those constraints before parsing the string. Parsing accepts one
leading sign and case-insensitive ASCII digits; it does not trim space,
accept separators, or accept non-ASCII digits. A `0b`, `0o` or `0x` prefix
is stripped only if followed by another byte and the base is auto or
matches. Otherwise it remains in the numeral (so `int("0b0", 16)` is
176). Auto-base without a recognized prefix rejects a multi-byte
leading-zero numeral unless it is all zeros. No source-token grammar
changes: the lexer only shares the ASCII digit decoder.

Without a base, integers pass through, Booleans become 0 or 1, and
finite binary64 values truncate toward zero from the exact stored
value. No intermediate decimal roundtrip or machine-width integer
conversion occurs; the result is unbounded, including for finite floats
outside signed 64-bit range. Both infinities and NaN fault. Other
carriers are rejected; bytes and host protocols are not added.

The text work bound is **4,096 input bytes**, checked after validation
of the base and before inspecting the digits. It does not cap integer
arguments or result magnitude. `DigitsValue` interprets each digit by
its positional weight; `scanDigits_iff` proves exact Horner
accumulation. `readsInteger_iff` covers sign and prefix selection;
`convertsInt_iff` and `intCalls_iff` cover the exact success or fault.
`intCall_state` preserves the entire reached operand state on both
exits, with no heap allocation or change to iterator guards.

## Float conversion

Default `float()` returns positive zero. `float(x)` maps Booleans to zero
or one, uses exact nearest-even conversion for integers, and returns an
existing binary64 value unchanged, even for signed zero and NaN payloads.
After ordinary operand evaluation and expansion, any keyword faults before
arity or conversion. With no keywords, excess positionals fault before
conversion. Non-numeric, non-string carriers are rejected.

The [pinned Go builtin](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L391-L444)
and [Go 1.25.14 text grammar](https://github.com/golang/go/blob/go1.25.14/src/strconv/atof.go)
separate special spellings from finite numerals. The checked text parser
accepts an optional ASCII sign, decimal significands with optional `e`
exponents, and `0x` hexadecimal significands with mandatory `p` exponents.
Either may use a point; the significand needs at least one digit. Separators
must join digits, except that a hexadecimal prefix may precede one before a
hex digit. Exponent digits are decimal. Exact case-insensitive `Inf`,
`Infinity` and `NaN` accept either sign; signed NaN spellings yield the same
pinned `0x7ff8000000000001` word. No trimming or Unicode digits/signs are
admitted. An empty string has its own fault. These are runtime string rules,
not changes to source tokens.

`FloatText.ReadsToken` specifies signed coefficients and exact scales.
Only after recognition does rounding use a rational and the certified
binary64 nearest-even converter, including subnormal ties, carry to the
least normal, and the overflow midpoint. A finite spelling that rounds to
infinity faults (as does an overflowing integer, with a distinct fault).
An invalid suffix wins over overflow. Underflow to zero retains the text
sign. There is no host floating-point parse or intermediate rounding.

Text is checked up to **768 bytes**; a valid nonzero finite token is rounded
only when the absolute adjusted exponent is at most **4,096** (decimal or
binary powers, after subtracting the fractional digit scale). The length
check precedes scanning; invalid syntax wins over the exponent cutoff; zero
coefficients need no exponentiation. Bounds are checked-only faults and
apply neither to integer inputs nor to existing float values. Bytes, host
values and optional provisioning are unchanged.

See [`readsToken_iff`](../../../Silmaril/Languages/Starlark/FloatText/Thms.lean)
and [`roundsFloat_iff`, `convertsFloat_iff`, `floatCalls_iff` and `floatCall_state`](../../../Silmaril/Languages/Starlark/Functions/Builtins/FloatConversion/Thms.lean).
The call rules preserve the complete state reached by operand evaluation on
success or failure, with no allocation or guard change.

## Resolved binary64 values

A resolved client can supply `Starlark.Value.float bits` through the scalar
value branch of the existing store. The `UInt64` is the binary64 interchange
encoding. Lean's structural equality distinguishes all different bit
patterns, including the two zero signs and distinct NaN payloads. This
low-dependency carrier preserves the same bits as Silmaril's IEEE `F64`.
[Value definitions](../../../Silmaril/Languages/Starlark/Defs.lean) · [IEEE model](../../../Silmaril/Numeric/Ieee754.lean)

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
[Pinned floats][spec-floats] · [Pinned abs][abs] · [Go abs][go-abs] · [Operator theorems](../../../Silmaril/Languages/Starlark/Binary64/Thms.lean)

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
[Binary64 theorems](../../../Silmaril/Languages/Starlark/Binary64/Thms.lean) · [Scalar theorems](../../../Silmaril/Languages/Starlark/Thms.lean) · [Pinned Go controls](../../../scripts/starlark/binary64/check.go)

## Numeric dictionary keys

An integer or binary64 key encodes the exact comparison observation. Finite
codes use signed `2⁻¹⁰⁷⁴` units, each infinity has its own tag, and NaN codes
share one tag. Booleans have a separate code from every number.
`scalar_key_eq_iff_eq` proves equality of scalar key encodings exactly when
language `==` returns `True`. `scalar_key_match_iff_eq` gives the same result
for the Boolean test that dictionary lookup and replacement use.
[Pinned dictionaries][spec-dicts] · [Pinned hashing][spec-hashing] · [Key theorems](../../../Silmaril/Languages/Starlark/Lists/Thms.lean)

Updating through an equivalent key keeps the original displayed key and
its iteration position. The fixtures check the original signed-zero and
NaN bits, and lookup through both an integral float and its equal integer.
Tuple allocation composes the field codes in its cached encoding. Nested
tuples therefore match when their corresponding numeric fields compare
equal, and an unhashable list field still makes its enclosing tuple
unhashable. [Resolved list and tuple comparison](starlark-lists.md#list-and-tuple-equality-and-membership)
traverses actual fields under a separate depth policy. [Dictionary equality](starlark-lists.md#dictionary-equality)
uses the key cache for correspondence and the bounded comparator for values.
[Pinned Go replacement][go-key-insert] · [Lean fixtures](../../../Silmaril/Languages/Starlark/Binary64/Checks.lean) · [Go controls](../../../scripts/starlark/binary64/check.go)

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
[Expression profile](starlark-frontend.md#integer-and-binary64-arithmetic-expressions) · [Go conversion][go-float] · [Pinned float conversion][spec-float-conversion] · [Go controls](../../../scripts/starlark/binary64/check.go)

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
[Operational rules](../../../Silmaril/Languages/Starlark/Functions/Builtins/Operational/Defs.lean) · [Built-in theorem](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Cursor theorem](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean) · [Lowering theorem](../../../Silmaril/Languages/Starlark/Functions/Lowering/Thms.lean)

## Bound list append

A bound `list.append` is a true `builtin_function_or_method` that carries
the receiver's heap address. It accepts one positional value of any admitted
type. The dispatcher uses the existing builtin argument and expansion rules.
The shared `appendAt` primitive appends the value by reference and returns
`None`. The independent `Appends` rules distinguish a missing or wrong-kind
cell, a frozen list, an active iterator, and the exact single-cell update.
[UTF-8 entry point](starlark-frontend.md#bound-list-append) · [Operational rules](../../../Silmaril/Languages/Starlark/Lists/Operational/Defs.lean)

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
[Go extension loop][go-list-extend] · [Edit and iterator theorems](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean)

CPython permits these mutations during list iteration and treats plain
strings as iterable. The common controls compare results, error categories,
effects and list contents. Bound list methods retain the existing exclusion of language identity
and dictionary keys. Dictionary receivers use the separate clear rule
below.
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/BoundMethodChecks.lean)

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
[Proofs](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/ListPopChecks.lean)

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
[Proofs](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/ListInsertChecks.lean)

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
[Search and method agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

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
[Pinned spec on remove][spec-list-remove] · [Pinned spec on index][spec-list-index] · [Pinned Go remove][go-list-remove] · [Pinned Go index][go-list-index] · [Go bounds][go-list-index-bounds] · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/ListSearchChecks.lean)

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
[Independent rules and agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

The pinned spec describes the optional slice and tuple alternatives. It
allows 8-bit or 16-bit string elements. This profile follows pinned Go's
UTF-8 bytes, signed-width conversion, and reached tuple checks. CPython
indexes by Unicode code point, accepts Boolean and wider integer bounds,
and returns `False` for the tested empty affix when the start exceeds the
length or the window is reversed. The same-source controls distinguish
those cases. Attribute stores, discovery, host receivers, and bound-method
identity and keys remain outside this slice.
[Pinned spec on startswith][spec-string-startswith] · [Pinned spec on endswith][spec-string-endswith] · [Pinned Go predicate][go-string-affix] · [Pinned Go bounds][go-list-index-bounds] · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringAffixChecks.lean)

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
[Proof headers](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringSearchChecks.lean)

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
[Pinned count spec][spec-string-count] · [Pinned Go count][go-string-count] · [Go 1.25.14 count][go-stdlib-string-count] · [Proof headers](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringSearchChecks.lean)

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
The checked partition inputs contain well-formed UTF-8. Ordinary indexing
can also produce raw string fragments; a raw receiver does not yet bind
this method. The defensive output rejection is unreachable on admitted values. `stringPartitions_iff_stringPartitionAt`
relates the independent field, failure, and exact fresh-cell rules to the
regular builtin and tuple allocator.
[Proof headers](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringPartitionChecks.lean)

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
[Proof headers](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringRemoveAffixChecks.lean)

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
[Proof headers](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringReplaceChecks.lean)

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
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringSplitChecks.lean) · [Pinned split spec][spec-string-split] · [Pinned rsplit spec][spec-string-rsplit] · [Pinned Go split paths][go-string-split] · [Go 1.25.14 whitespace][go-split-space]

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
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringStripChecks.lean)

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

## `print` with an explicit output profile

`Print.prepare` takes an already-expanded call and the reached heap. It binds
only `sep`, in keyword order, with one ASCII space as the default. `None` and
bytes are not separators; ordinary and raw-byte Starlark strings are. The
first unknown keyword, bad separator type, or duplicate separator wins before
rendering. No Go diagnostic text is projected by this API.

Successful preparation yields one byte payload, which may be empty. Top-level
strings and bytes are copied as octets; other arguments use the checked repr
plan, so strings inside aggregates are quoted. Separators occur only between
positionals. There is no UTF-8 repair or appended newline. This profile limits
positionals to 1,024 and total result size to 65,536 bytes, with shared scan and
quote-work preflights and the existing depth limit. Go has a wider rendering
profile (including nested bytes, range and callable spellings, and cycle
markers). This port retains the checked renderer’s faults for those cases.

`prepares_iff` relates the direct judgment to the pure function. `pack_ok`
identifies the exact concatenated octets and preflight bounds. `prepareAt_iff`
and `prepareAt_staged` preserve the reached state and give the same result
once operands have been evaluated and expanded in related states. Neither
installs a name in the resolver nor adds evaluator output or a `None` return.

`Print.Delivery.deliver` is the separate reached-state output step. It runs
preparation before checking the explicitly configured `State.printTrace` sink.
Success appends one payload (including an empty payload) and returns `None`.
An absent sink or a trace with 1,024 or more entries is a checked fault,
not a silent drop; all failures return the same reached state. The trace
is distinct from assert-module `report`; this API makes no claim about
cross-channel interleaving. The delivery judgment and its pure function
agree, and the staged relation observes exact output bytes and faults after
equal operand expansion. Caller and module restoration retain the reached
trace, and the loader theorem for a cache hit preserves the whole session.

Set `Lowering.Resolve.Profile.print := true` on each source entry that
should resolve the native `print` name. For linked source, put that profile
on `Frontend.Module.Loader.ConfiguredEntry.resolve`. Locals, captures and
module bindings (including imports) shadow the universal. A producer's
profile does not enable the name in an importer, but a producer can export a
callable value or a closure that uses it. Such calls use the reached session's
sink. Supply `State.printTrace := some #[]` explicitly in the caller or
`Loader.Session.runtime`; selecting the name alone never creates a sink.

`print` dispatch uses ordinary callee and operand evaluation, then argument
expansion (`**` checked before `*`), and then preparation and delivery. It
returns `None` on success and preserves prior events if a later step fails.
Preparation and sink refusals are typed runtime faults, not a projection of
Go error text. Cold imports run in the same session and append to its trace;
a cache hit does not replay events. The operational invocation rule uses the
independent delivery judgment, and the existing expression agreement and
staging theorems transport the exact trace, ignoring only compiler scratch.

Go invokes its thread callback once, or falls back to stderr without a callback.
The Lean profile does not use that fallback or a hidden host. In pinned
`function.star` chunk 9, the only `print(x)` faults while reading its
uninitialized operand, before invocation; the other two assertions catch
independent uninitialized reads. The default profile still refuses the name.
With the output profile, the checked local-read diagnostic below permits this
chunk to complete without any print events; that is not whole-file completion.

### Uninitialized local reads in `catch`

When a reached read produces `.uninitialized` for a local binding with an
admitted ASCII source identifier, `catch` returns the bytes of
`local variable NAME referenced before assignment`, inserting the actual
binding's unquoted spelling. This covers a direct local, an empty owned cell
and an empty captured cell; pinned Go uses the same message for `LOCAL`,
`LOCALCELL` and `FREE`. The fault already carries the binding from the read,
so the projection neither rereads the slot after frame restoration nor
changes resolution, evaluation order, assignment, or the uncaught typed fault.
Global faults, unresolved names, invalid or compiler-internal spellings,
dangling addresses and wrong cell kinds are not projected by this rule.

The reached state (including the two output traces and iterator guards) is
preserved by projection. A failed `print` operand still prevents delivery,
while successful earlier prints survive. With the explicit output profile,
unchanged `function.star` chunk 9 and `assign.star` chunk 27 can test the
local message with no callback events. Native print admission is unchanged.

[Pinned Go read instructions](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L631-L669) · [Catch proofs](../../../Silmaril/Languages/Starlark/Functions/Builtins/Catch/Thms.lean)

[Delivery proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Print/Delivery/Thms.lean)

[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Print/Thms.lean) · [Pinned Go print](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L798-L825)

## Bound string splitlines

Ordinary UTF-8 source admits direct and saved `splitlines` with stock
argument preparation and the established spreads. A saved method keeps
its immutable receiver. After reached operand evaluation, dispatch checks
keywords, positional arity, and then the optional `keepends` value.
Omission supplies `False`. An explicit argument must be a Boolean,
including on an empty receiver.

The reached `.stringSplitLinesKeepEndsType` fault projects through explicit
`catch` as `splitlines: for parameter 1: got TYPE, want bool`, using the
argument's pinned type name, without inspecting its value or the receiver.
This is a diagnostic rule, not a conversion. A saved method retains the
same name. Receiver, operand and expansion faults precede binding; keyword
and excess positional failures remain typed but unprojected. Without
`catch`, the same type error escapes as a typed runtime fault. The
[dispatch and call contracts](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringSplitLines/Thms.lean)
show exact state preservation at refusal and preservation up to scratch
under staging, including the previous assignment destination.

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

[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringSplitLinesChecks.lean) · [Pinned splitlines spec][spec-string-splitlines] · [Pinned Go splitlines][go-string-splitlines] · [Pinned Go positional checks][go-positional-unpack]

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
[Proofs](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringJoinChecks.lean) · [Raw fragment controls](../../../Silmaril/Languages/Starlark/Frontend/Module/RawStringJoinChecks.lean)

Pinned Go appends raw bytes for every string and separator, so both valid
reassembly and invalid output agree with the checked byte observation.
It calls `Done` after iterator acquisition on success and on an element
error. The same-source oracle checks the retained edit and subsequent host
mutation after a type error. Go accepts the 65,537-byte raw result that the
checked cap rejects. CPython's text controls share valid UTF-8 results
and differ on plain string iteration and the tested iterator mutation.
Sets and host iterables remain outside the checked join profile.
[Pinned join spec][spec-string-join] · [Pinned Go join][go-string-join] · [Pinned Go argument checks][go-positional-unpack] · [Raw bytes oracle](../../../scripts/starlark/unicode/raw-join-oracle.go)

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
raw fragments. All three conversions admit `None`, Booleans, integers, and
[scalar floats](#scalar-float-text).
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
[Renderer and proof](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringQuote/Thms.lean) · [Table reproduction and exact-byte oracle](../../../scripts/starlark/unicode/README.md#string-quoting)

Rendering ranges, `.elems()` views, functions and builtins remains open. A reached excluded value raises a format-value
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
[Format rules and proof](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringFormat/Thms.lean) · [Call agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Module agreement](../../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

Pinned Go also renders excluded values and returns over-cap strings. The
same UTF-8 controls show CPython allowing nonempty format specifications,
`!a` and element access, choosing different repr quotes, and evaluating a
starred argument before an earlier explicit keyword in the tested call.
Raw-fragment controls compare Lean and Go byte observations.
[Format controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringFormatChecks.lean) · [Unicode and raw quote controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringQuoteChecks.lean) · [Oracle reproduction](../../../scripts/starlark/unicode/README.md#string-format)

## Bound string codepoint views

`string.codepoints()` yields single-scalar strings; `string.codepoint_ords()`
yields their integer ordinals. Both are saved zero-argument bound methods on
text and raw strings. Actual expressions run before keyword validation,
which precedes the positional arity check. The view retains the exact input
bytes and mode, reports type `string.codepoints`, and is truthy even when
empty. Equality compares mode and original bytes, not decoded output;
ordering, hashing, `len`, indexing, slicing and membership in the view fail.
Stock and nested rendering quote those same bytes and append the method suffix.

`RuneCursor` starts at byte offset zero. A canonical UTF-8 scalar prefix
consumes its width; if no scalar starts there, it emits U+FFFD and consumes
exactly one byte, including for a truncated prefix. A literal U+FFFD consumes
three bytes. End-of-input is the only exhaustion condition on a reached cursor.
`RuneSteps` specifies the transitions in terms of canonical scalar encodings,
independently of the decoder call. `runeSteps_iff` checks both directions.
`RuneCollects` specifies ordered, complete traversal and `RuneTests` specifies
short-circuiting traversal without any premise about the unread suffix.
Their agreement theorems connect the relations to the executable.
[Cursor contracts](../../../Silmaril/Languages/Starlark/Lists/Iteration/Codepoints/Thms.lean)

| Consumer | Checked contract or current boundary |
|---|---|
| `list`, `tuple` | Traverse forward once, then allocate the fresh result; no length query or pre-count. These materializers retain their existing uncapped collection profile. |
| `any`, `all` | Visit only until decisive or exhausted. An ordinal NUL is false; a one-scalar text value, even NUL, is true. The reached state is unchanged. |
| `enumerate` | [Bounded sequential collection](#enumerate) admits up to 1,024 yields. It uses byte-offset exhaustion only to distinguish equality from exceeding the bound. |
| `reversed` | [Bounded sequential collection](#reversed) saves up to 1,024 yields in forward order, then reverses them on exhaustion. The existing counted contract is unchanged. |
| `sorted` | [Bounded sequential collection](#sorted-and-callable-keys) admits up to 20 yields, then runs the ordinary key and stable-insertion phases. A live cutoff does not invoke keys. |
| `zip` | [Mixed rows](#zip) step left to right through the shortest input's first EOF, retaining the discarded prefix in the step trace. Up to 1,024 complete rows; the all-counted path is unchanged. |
| `min`, `max` | [Streaming extrema](#streaming-min-and-max) use the same 1,024-item budget and visit/key/comparison order as counted inputs, with byte-offset exhaustion. No unused tail is collected. |
| Loops and lowered comprehensions | [Sequential traversal](starlark-functions.md#codepoint-view-traversal) decodes one item before binding and running the body, with early exits and exact guard restoration. |
| Unpacking, `*` spread, `join`, collection edits and constructors | The counted cursor paths are unchanged. Convert explicitly with `list` or `tuple` when appropriate. |

The byte-based termination measure is separate from the counted cursor API.
No mutable iterator guard is acquired by a codepoint view. Host and optional
iterables are not enabled. Source controls wrap the expressions extracted
from pinned Go `starlark/testdata/string.star:50–54,59–63`, including raw
slices. The wider controls distinguish consumer refusals from an unchanged
literal-escape refusal.
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringCodepointChecks.lean) · [Oracle fixture exporter](../../../scripts/starlark/frontend/StringCodepointFixtures.lean)

## Bound string elem_ords

`str.elem_ords()` captures the exact byte source in a saved zero-argument
method. Actual operands are evaluated and expanded by the ordinary call
rules; keyword rejection precedes positional arity. Dispatch allocates
nothing and preserves the reached state on success and failure. The resulting
immutable `string.elems` view is always truthy, has the byte length, and
normalizes negative indices using that length. It yields an integer in
`0..255` per byte, even for invalid UTF-8 fragments. The cursor retains the
source array and current offset without copying or decoding the suffix, and
acquisition installs no heap guard. Existing consumers impose their own
work limits and retain their own guards. The cursor suffix theorem compares
against an independent map of unsigned bytes; indexing specifies the exact
error or value and state.

The pinned Go `stringElems` is a comparable value struct with the string
and ordinal flag. Separately constructed ordinal views of equal byte
strings compare equal, but an ordinal view and an `.elems()` view do not.
The ordinal view rejects ordering, slicing, membership as a target, and
hashing. Stock and field rendering reuse the bounded quote planner: the
source is quoted and followed by `.elem_ords()`, including inside a
collection. This is not a general claim about bound-callable equality or
unrelated value pairs.

The default Go oracle runs expressions extracted from `string.star:68–74`
in `out` assignments, without the host assertion harness. The raw-slice
expression now also agrees: [string slicing](starlark-functions.md#string-slice-reads)
preserves the continuation bytes and ordinary concatenation preserves them.
Codepoint views, bytes values, optional sets and provisioning are unchanged.
[Cursor and index theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringElems/Thms.lean) · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringElemOrdsChecks.lean)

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
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringIsSpaceChecks.lean) · [Pinned isspace spec][spec-string-isspace] · [Pinned Go character predicates][go-string-character-predicates] · [Go 1.25.14 whitespace][go-split-space]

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
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringCharacterChecks.lean) · [Table provenance and reproduction](../../../scripts/starlark/unicode/README.md) · [Pinned isalpha spec][spec-string-isalpha] · [Pinned isdigit spec][spec-string-isdigit] · [Pinned isalnum spec][spec-string-isalnum] · [Pinned Go character predicates][go-string-character-predicates]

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
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringCaseChecks.lean) · [Pinned casing implementation][go-string-casing] · [Pinned islower spec][spec-string-islower] · [Pinned isupper spec][spec-string-isupper] · [Pinned istitle spec][spec-string-istitle]

The Unicode 15.0.0 table combines the fold-cased bit, two mapping identity
observations and the title transition class in labelled intervals. It
uses the same proved interval search as Letter and Decimal Digit.
Exhaustive verification covers every valid Unicode singleton in all
three methods and in the contexts that distinguish title transitions and
mapping stability.
[Table provenance and reproduction](../../../scripts/starlark/unicode/README.md#casing-predicates)

## Bound string lower, upper, capitalize and title

Direct and saved lower, upper, capitalize, and title use the ordinary zero-argument stock call path. The immutable receiver is captured at selection. Keyword rejection precedes arity. Argument effects and earlier failures remain in the reached store.

The checked implementation uses pinned Go simple mapping targets for each scalar. Capitalize title-maps the first scalar and lower-maps the rest. Lower and upper apply their mapping to every scalar. Title title-maps after a boundary and lower-maps after a cased emitted scalar, then derives the next transition from that emitted scalar.

A first pass computes exact UTF-8 output size. The 65,536-byte ceiling is enforced before the second pass builds the result. Oversize errors retain reached effects and allocate no language heap cell. Independent scalar conversion rules prove the exact result or size error and complete store.
[Proof header](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [UTF-8 controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringCaseConversionChecks.lean) · [Mapping provenance](../../../scripts/starlark/unicode/README.md#simple-mappings) · [Pinned Go conversion paths][go-string-capitalize] · [Pinned Go title and upper][go-string-title-upper]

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
[Carrier and key encoding](../../../Silmaril/Languages/Starlark/Lists/Defs.lean) · [Byte and key agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringElems/Thms.lean)

Independent byte rules characterize every emitted string and the order of
materialization. `readStringElems_iff` covers index failure and the exact
byte and reached store on success. `invokes_iff_invoke` composes the rules
with stock argument errors, the exact fresh list or tuple cell, and the
state left by call preparation. The same UTF-8 source exercises direct
and saved methods, both constructors, valid ASCII elements, and raw bytes.
[Checked calls](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean) · [Shared source and Lean controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringElemsChecks.lean) · [Go oracle](../../../scripts/starlark/unicode/elems-oracle.go)

### Shared element-view cursor

Acquiring an element view starts a fresh cursor at byte offset zero, with
no heap guard or eager materialization. Each advance uses the same
one-byte string constructor as indexing. `stringElemsSuffix_iff` proves
the independent yield rules for every offset. `stringElemsForIn_iff`
composes the cursor and the body's rules on exact outcomes after restoring
the incoming iterator stack, including on break, return, binding failure
and body failure. The standard source and module agreement covers the
checked loops and comprehensions.
[Cursor proof](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringElems/Thms.lean) · [Loop agreement](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean) · [UTF-8 module agreement](../../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

Unpacking checks the remaining byte count before writing the target node.
Pinned Go reads up to the requested count plus one and calls `Done` before
writing that node. On this immutable view, both report matching counts
and retain earlier sibling writes on a nested mismatch. Positional
spreading appends yields in byte order after explicit positional values.
Both evaluators run all reached operand expressions, validate the mapping
spread first, and bind arity after successful expansion.
[Pinned Go unpack](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L508-L532) · [Pinned Go spreads](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L325-L375)

The same cursor serves `list`, `tuple`, `enumerate`, `zip`, `any`, `all`, `join`, `list.extend`,
in-place list `+=` and dictionary update. Update accepts a view of length
two as a pair. Used as the outer iterator, a nonempty view yields a
plain string first, which fails the pair iterator check. Plain strings
in either storage representation remain noniterable.
[Same-source success and fault controls](../../../Silmaril/Languages/Starlark/Frontend/Module/StringElemsCursorChecks.lean) · [Pinned Go observations](../../../scripts/starlark/unicode/elems-cursor-oracle.go)

Further byte-aware string operations remain open, including ordinary
concatenation, slicing, membership, text methods and raw
keyword names. The standalone Go dictionary bridge retains its UTF-8 key
family. [`reversed`](#reversed) also consumes this byte view. Starlark
`bytes` and Go's other string views remain separate families.

## Enumerate

Default source resolves `enumerate` through the ordinary universal-name
fallback, after lexical and predeclared bindings. Standard call preparation
runs operands before dispatch, with its existing spread and call-error rules.
`enumerate(iterable[, start])` rejects keywords before arity, a noniterable
carrier before `start`, and an invalid `start` before cursor acquisition. The
start must be an integer in the signed 64-bit range (not `bool`); the default
is zero and successive indices wrap as in the pinned Go build on 64-bit hosts.

The existing list, tuple, dictionary-key, range, and string-element-view
cursors determine row order. Their exact-length preflight still rejects over
1,024 items before any advance. Optional set and host iterators are outside
this materialization cursor contract.

Both codepoint views use a separate sequential path, starting at byte zero
without a guard. Each advance yields the original scalar or ordinal (or one
replacement yield per malformed byte). The index increments per yield, not
per byte. The collector takes at most 1,024 ordered yields and tests the
frontier for exhaustion without decoding item 1,025. A live frontier returns
`.enumerateSequentialLimit 1024` without allocating result objects; no exact
total is inferred. The counted cutoff retains `.enumerateWorkLimit items`.
Both happen after argument effects and validation. Go has no corresponding
cutoff. Its unknown-length branch advances and appends an indexed pair per
yield until EOF; the checked model stages the shallow values before publishing
any rows and exposes no allocator or iterator callbacks during collection.

On success both paths allocate fresh two-field tuples in order, then a fresh
outer list, even for empty input. The fields retain the original item values
or references. Acquired exits restore the exact incoming iterator stack,
including already-active guards on the same input.

`enumerates_iff` relates the independent cursor/row rules to
exact operational outcomes, including allocation and failure priority.
`enumeratesCursor_layout` gives consecutive row addresses, their fields, the
fresh list address, and preservation of the old heap prefix. The common builtin
and call correspondence lemmas compose this boundary without changes to source
grammar or argument normalization. `boundedPrefix_iff` specifies the reached
values and frontier independently of collection, and `boundedPrefix_length`
proves that a live frontier consumed exactly the yield budget. The sequential
branch uses the same tuple-row allocation judgment. This is not an assertion
about Go heap layout.
[Proof contract](../../../Silmaril/Languages/Starlark/Functions/Builtins/IterableRows/Thms.lean) ·
[Source and state checks](../../../Silmaril/Languages/Starlark/Frontend/Module/EnumerateChecks.lean) ·
[Pinned Go][go-library]

To replay the source controls, build `+Silmaril.Languages.Starlark.Frontend.Module.EnumerateChecks`
with `lake build --wfail`, then run
`lake env lean --run scripts/starlark/frontend/EnumerateFixtures.lean <output-dir>`.
In the pinned starlark-go checkout, run `go run` on this repository's
[`inline-def-oracle.go`](../../../scripts/starlark/frontend/inline-def-oracle.go)
with that output directory. The first two fixtures preserve the exact corpus
call expressions but replace the test-host assertions with `out` assignments.
The oracle reports the 1,025-item case as a wider Go control, not a shared
success. `CodepointEnumerateChecks` and `CodepointEnumerateFixtures.lean`
add unchanged custom rune-view witnesses for signed wraparound, malformed
UTF-8, exact cap, validation/effect priority, result freshness and enclosing
guards. Its mixed-codepoint `zip` controls also replay against the mixed-row contract below.

## Zip

`zip(*iterables)` takes zero or more positional arguments. Standard call
preparation evaluates operands (including keyword values) before dispatch;
`zip` rejects keywords before inspecting any iterable. It acquires every
column left to right, reporting a one-based position for the first
noniterable. An earlier empty iterable does not mask a later invalid column.

For all-counted inputs (list, tuple, dictionary keys, range, or string element
view), the shortest exact length determines how many rows to advance, in
left-to-right column order. With no arguments there are no rows. This is the
pinned Go sized path and the checked `commonRemaining` / `synchronizedRows`
schedule is unchanged. Setup uses the existing snapshots and advances no
cursor. The exact shortest length is checked against the 1,024-row cap
**after setup and before any advance or row allocation**.

Either codepoint view selects the unknown-length path, even alongside a
known-empty column. There is no rune pre-count. After successful setup, each
row starts at the first column and stops at the first EOF, even if earlier
columns already advanced. `zip([], view)` never advances the view, while
`zip(view, [])` can advance it once and discard that value. The independent
`SequentialRowSteps` judgment records the yielded values, their advanced
cursors, the EOF column, and the untouched suffix. Only complete rows are
candidates for the result.

At 1,024 complete mixed rows, non-decoding exhaustion tests look for the
first empty frontier. If there is one, the ordinary final partial row still
steps exactly its prefix and then stops. If all columns can yield, the
checked path returns `.zipSequentialLimit 1024` without stepping row 1,025
or allocating any result objects. Thus a later invalid carrier or acquisition
fault wins before the scan, and EOF at the bound wins over cutoff. The
lookahead is an intentional difference from unbounded Go, which just calls
`Next` and would produce the extra complete row. There are no user callbacks
or step faults in the checked carriers, and no unused suffix is decoded.

Every row is a fresh tuple containing the yielded references in argument
order, followed by one fresh mutable list. Tuple/list allocation preserves
the prior heap prefix, not Go's packed tuple representation. Go retires all
acquired iterators in argument order, including on a later setup failure.
The checked acquisition judgment records guard occurrences in argument order
(including aliases); a codepoint cursor owns no guard. With no retirement
callbacks, the model restores the original iterator stack at once, including
duplicate enclosing guards. This holds after success, late setup failure,
and either cutoff. An error returns exactly the state reached by argument
evaluation. Arbitrary unknown-length and host iterators, optional set
materialization, bytes, and other unprovisioned families remain excluded.

[Counted row schedule](../../../Silmaril/Languages/Starlark/Lists/Iteration/Synchronized/Thms.lean) ·
[Mixed row and cutoff trace](../../../Silmaril/Languages/Starlark/Lists/Iteration/Synchronized/Sequential/Thms.lean) ·
[Exact results and cleanup](../../../Silmaril/Languages/Starlark/Functions/Builtins/Zip/Thms.lean) ·
[Checked UTF-8 fixtures](../../../Silmaril/Languages/Starlark/Frontend/Module/ZipChecks.lean) ·
[Pinned Go zip](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1157-L1210)

To replay, build `+Silmaril.Languages.Starlark.Frontend.Module.ZipChecks` with
`lake build --wfail`, run `lake env lean --run scripts/starlark/frontend/ZipFixtures.lean <output-dir>`,
then run the same pinned [`inline-def-oracle.go`](../../../scripts/starlark/frontend/inline-def-oracle.go)
on that directory. Corpus controls use exact call expressions without the
test host, plus a standalone path pairing program using the `paths.star`
loop header. For mixed controls, build `CodepointZipChecks` and replay
`CodepointZipFixtures.lean` with the same commands. Those controls cover
malformed data, both placements of an empty column, late errors and guard
retirement, exact-cap EOF at different positions, and wider Go at 1,025 rows.

## Distinct bytes observations

[Binary literals](starlark-frontend.md#distinct-bytes-literals) produce an
immutable immediate byte array with no heap edge. It is never an ordinary
string, even if the payload is valid UTF-8 or happens to match an ordinary
raw string byte-for-byte. Direct `==`/`!=` compare the entire byte sequences
of two binary operands; exactly one binary operand compares unequal.
Composite equality, collection element comparison, and ordering do not use
this direct rule. [Binary membership](starlark-lists.md#binary-bytes-membership)
and [subscript reads](starlark-functions.md#binary-subscript-reads) have their
own byte-level rules.
`type` returns `"bytes"` and `len` counts bytes, including NUL and invalid
UTF-8. The reached observations use ordinary operand evaluation and call
delivery, then leave the reached state unchanged.

[`BinaryEquals`](../../../Silmaril/Languages/Starlark/Lists/Comparison/Thms.lean)
and [`bytesObservations_exact`, `bytesComparison_exact`](../../../Silmaril/Languages/Starlark/Frontend/Module/Bytes/Thms.lean)
state the direct observations. Binary `repr`, aggregate rendering of binary
leaves, hashing (including dictionary keys), arithmetic, ordering, and direct
iteration over binary carriers remain outside this profile.

### Binary truth

A binary payload is false exactly when it has zero bytes. Truth tests do not
decode the payload: a single NUL or malformed UTF-8 byte is true. The shared
[`BytesTruth` judgment and `bytesTruth_iff`](../../../Silmaril/Languages/Starlark/Lists/Iteration/Thms.lean)
state the exact result and preservation of the entire reached state.
`bool` uses this same test after ordinary argument delivery and validation;
[`invokesBoolBytes_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)
relates a one-positional-argument call to the judgment. Tests in branches,
conditional expressions, and comprehension filters use the same rule. `not`
negates the test; `and` and `or` still return the selected operand, not a
converted Boolean. `all` and `any` can test binary elements of admitted
containers but cannot iterate a binary payload directly.

At go.starlark.net revision `4f4267fb140d1e8b91c9bce55cee2f809e8840dd`,
`starlark/testdata/bytes.star:44–46` tests truth after constructing the
binary values. It is not a standalone default-host module: its line 3
loads the upstream test-only `assert.star`. Go without a loader stops on
that `load`. Lean reports reserved `assert` at `10:1` on the full file;
its unchanged prefix through line 9 instead rejects the imported name
at `3:21`. The four assignments on lines 6–9 pass independently. Operand
probes use `bool(hello)`, `bool(goodbye)`, and the unchanged `not empty`
expression outside the assertion harness. These probes do not establish
whole-file support. Direct [`str`](#binary-str), [`repr`](#binary-repr), and
[ordering](starlark-lists.md#direct-byte-ordering) are separate contracts,
as are dictionary keys and public hash.

### Binary str

`str(bytes)` converts a reached binary payload to an ordinary UTF-8 string.
The shared rune decoder retains valid scalar encodings (including NUL and
an already encoded U+FFFD), replacing each malformed input byte with one
U+FFFD. It does not quote, emit `b` syntax, or pass a malformed raw string
through. The ordinary-string `str` path, including raw strings, is still
identity. The output cap is 65,536 bytes, measured after transcoding. The
scan retains only a fitting prefix; once the cap is crossed, it measures
the remaining decoded widths for the exact `.sequenceSizeLimit` fault
without building an oversized result. Go has no corresponding cap.

[`BinaryStr.converts_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/BinaryStr/Thms.lean)
checks the complete transcode against independent canonical-prefix and
malformed-byte steps. [`invokesBinaryStr_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)
relates the exact result or fault to the full state after ordinary argument
preparation. Only direct calls to `str` take this transcoding path. The
binary literal renderer below is separate from it, as are format fields,
aggregate leaves, and `fail`.

At Go pin `4f4267fb140d1e8b91c9bce55cee2f809e8840dd`, the six calls in
`bytes.star:50–55` run independently of the assertion host. Line 51 preserves
`hello, 世` and emits two replacement scalars for the truncated suffix;
line 55 emits three for `ed b0 80`. These are exact call operands in result
assignments, not execution of the original assertion statements. The
[frontend boundary](starlark-frontend.md#leading-loads-and-utf-8-graphs) is unchanged.

### Binary repr

`repr(bytes)` returns an ordinary string containing the pinned Go
`syntax.Quote` spelling with a lowercase `b` before the opening double
quote. ASCII named controls, double quote and backslash use their named
escapes; other non-printing ASCII and each malformed byte use lowercase
`\xhh`. Valid UTF-8 prefixes are recognized only to choose the quote
fragment: printable scalars keep their encoding, and other scalars use
`\u` or `\U` plus lowercase hex. An encoded U+FFFD and a malformed input
byte are not interchangeable. There is no conversion of the input payload
to a text value or replacement transcode; the generated quote is text.
The shared measuring pass counts the prefix and both delimiters against
65,536 bytes before assembly and reports the exact excess size. String
`repr` has no `b` prefix; `str(bytes)` stays unquoted. Aggregate leaves,
format fields and `fail` do not gain binary rendering in this slice.

[`BinaryRepr.renders_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/BinaryRepr/Thms.lean)
relates the renderer to the existing scalar and malformed-byte quote rules.
[`invokesBinaryRepr_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)
connects that result to successful argument preparation without altering
the reached state.

## Bound bytes elems view

For a `bytes` receiver, `.elems` binds the original octets. A nullary
call returns an immutable `bytes.elems` value, not a list. Direct `str`
and `repr` quote the bytes and append `.elems()`; neither decodes the
payload to construct the elements. The view is truthy even when empty,
unhashable, non-callable, and has no length, indexing, slicing, or item
assignment. Same-type view equality compares the raw payload. Saved
methods keep their original receiver, but builtin identity comparison
(including a saved method compared to itself) is still outside this
profile; Go compares bound builtin pointers.

The admitted consumers are `list(view)` and `bytes(view)`. Each starts
at offset zero on the same pure octet cursor and reads unsigned integers
in order, including NUL and malformed UTF-8. `list` checks the 65,536-row
limit before collecting and allocates one list. `bytes` goes through the
existing scanner and its 1,024-live-element cutoff, allocating no heap
cell. Direct rendering checks the 65,536-byte limit including the suffix.
These are Lean profile limits, not Go limits. Bare `bytes` is still not
iterable, and this slice does not admit the view in loops, comprehensions
as an iterator source, `*` expansion, or other iterable consumers.

The element, reconstruction, invocation, and staging contracts are in
`Functions/Builtins/BytesElems/Thms.lean`,
`Functions/Builtins/BytesElems/Invocation/Thms.lean`, and
`Functions/BytesElems/Thms.lean`. Call operands and spreads use the normal
ordered call rules; neither the view nor its consumers introduce callbacks.

## Bytes construction

`bytes(x)` uses ordinary operand evaluation and spread delivery. On the
reached actuals it rejects keywords first, then requires exactly one
positional argument. An existing binary payload passes through unchanged,
even when it contains invalid UTF-8. Valid ordinary text contributes its UTF-8
bytes. A raw *ordinary string* is scanned over the complete joined byte input:
valid prefixes keep their encoding, and each malformed byte contributes one
UTF-8 U+FFFD. This distinguishes an encoded replacement scalar, an invalid
sequence's individual bytes, and NUL. The text path is linear in input size
and has no extra work cap.

For list and tuple inputs, the constructor borrows the ordinary cursor in
yield order. Each visited element must be an actual integer in `0..255`;
there is no wrapping, coercion from bool or float, or suffix validation after
a reached fault. At the 1,024-visit limit, EOF succeeds; a live frontier
refuses without stepping or inspecting the next value. No result is published
before successful completion, and the constructor retires its cursor on every
exit. This admits neither the pin's general iterable path (including ranges,
dictionaries and string views) nor `.elems()` on binary values.

[`TranscodesBytes`, `ReadsByte`, `ScansBytes`, `BuildsBytes`, and `BytesCalls`](../../../Silmaril/Languages/Starlark/Functions/Builtins/BytesConstruction/Thms.lean)
characterize the exact payload or reached failure. `bytesCall_state` leaves
the complete reached state unchanged, preserving earlier operand effects and
all enclosing guards, including duplicate addresses. `bytes.star:6–9` are
checked as unchanged statements; the rest of the constructor/control evidence
uses original operands in wrappers rather than the upstream `assert` harness.

## Ordinal conversion

[`ord(x)` in the pinned Go implementation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L768-L795)
rejects keywords before requiring exactly one positional argument. These checks
run after ordinary operand evaluation and expansion. Other argument types
fail before any length check.

- A distinct `bytes` argument must have exactly one byte. Its value is the
  unsigned integer in `0..255`, even when the byte is not valid UTF-8.
  The wrong-length error records the exact byte count.
- An ordinary string must decode to exactly one rune. Valid UTF-8 consumes
  the scalar's full encoding; each malformed byte consumes one byte and
  supplies U+FFFD. Thus one malformed byte and the literal replacement rune
  both yield `65533`, but the latter consumes three bytes. An incomplete
  fragment containing multiple invalid bytes reports its full decoded count,
  counting each invalid byte separately. The decoder reads the entire joined
  ordinary payload; fragments that join into valid UTF-8 decode as one rune.

The length-fault scan runs without materializing a sequence, acquiring an
iterator or imposing a new count cap. [`Ordinal.ReadsBinary`, `Ordinal.ReadsText`
and `OrdCalls`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Ordinal/Thms.lean)
characterize the exact result or first reached error and preserve all reached
state. The source differential wraps the unchanged operands in
`bytes.star:110–112` and `string.star:40–47,53`; it does not enable the upstream
assert/loader or unrelated binary operations.

## Deterministic string hash

`hash(x)` accepts one positional string (including raw byte fragments) or
`bytes`. Ordinary call delivery evaluates operands first, rejects keywords
before arity, then checks the carrier. Dispatch does not change the reached
state. For text it returns a signed 32-bit integer. It does not expose the
heap key hash: for example, `hash("Aa") == hash("BB")` while a dictionary
retains both distinct keys.

The [pinned Go implementation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L507-L545)
starts from zero and folds `31*h + rune` with signed 32-bit wrapping. Its
`utf16.IsSurrogate` test is false for decoded Unicode scalars, including
supplementary characters: the pin returns `128512` for `hash("😀")`, not
the Java UTF-16 string hash. Each malformed byte yields U+FFFD; an encoded
U+FFFD yields the same coefficient but consumes three bytes. The checked
scan uses `RuneCursor`, one pass and a bounded word accumulator, without
building an intermediate sequence or acquiring a mutable iterator guard.
There is no new input cap or change to pre-existing string limits.

[`StringHash.Polynomial` and `hashes_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/StringHash/Thms.lean)
relate the independent unbounded polynomial over rune steps to its unique
signed 32-bit representative and the exact outcome/state. The full pinned
`string.star:162–169` block runs unchanged, including its key of 100 NUL
bytes from the [checked `\0` literal](starlark-frontend.md#ordinary-quoted-string-literals).
A separate `%c` witness keeps testing NUL produced at runtime.

### Binary hash

For `bytes`, the pinned builtin always calls the deterministic software
FNV-1a. Starting at 2166136261, it XORs each original octet into the word,
multiplies by 16777619, and wraps modulo 2³². It widens the resulting
unsigned word to a Starlark integer, so `hash(b"a")` returns 3826002220,
not a negative signed-32 result. No decoding, normalization, length cutoff
or new input cap is involved. A resulting zero stays zero. The physical
Go table instead uses a seeded hash at 12 or more bytes and reserves a
nonzero slot hash. The canonical dictionary's key codes are also unchanged.

[`Fnv32.word_toNat`](../../../Silmaril/Languages/Starlark/Lists/Fnv32/Thms.lean)
checks the word fold against the natural-number recurrence;
[`invokesBinaryHash_iff`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)
fixes the integer and exact reached state of the one-argument call.

## Explicit failure

`fail(*args, sep=" ")` is a default-profile builtin. The ordinary call path
evaluates operands and validates and expands the argument groups before
entering `fail`. It then examines the delivered keywords in order. Only
`sep` is accepted, at most once, with an ordinary string value (including
raw string bytes). `None` is not omission. Repeated explicit keyword syntax
is still rejected before evaluation; a duplicate delivered by `**` is a
runtime fault. Keyword faults retain their typed names and values rather
than implementing Go's diagnostic spelling suggestions.

Once keywords are valid, `fail` renders positional arguments left to right
against the reached heap. Top-level strings are unquoted bytes; nonstrings
use the checked stock renderer, which quotes nested strings. The result is
always an error, not a write to a sink. An explicit failure carries the
complete bytes, including `fail: `, separators between arguments only,
and any NUL or split UTF-8 bytes. No result is published, and `fail` itself
changes no state and owns no iteration guards or frames.

The existing stock-renderer limits still apply per argument, including
its cycle refusals and unsupported carriers. The complete message uses
the existing 65,536-byte sequence limit, including prefix and reached
separators. A render fault takes priority over the append check for that
argument; either fault suppresses later renders. Go can render cycles and
ranges and produce longer messages, so these remain wider controls.
[`FailSeparates`, `FailWrites`, and `FailCalls`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Fail/Thms.lean)
relate exact validation, rendering and state to the ordinary dispatch rule.
The four unchanged blocks of `builtins.star:233–240` include the unreachable
division after `fail()`.

## Reversed

Default `reversed(iterable)` takes exactly one positional argument. After
ordinary operand evaluation and expansion, a keyword faults before arity;
arity faults before the carrier check or heap access. The
[pinned Go builtin](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L975-L996)
unpacks an `Iterable`, not a `Sequence` or an `Indexable`. It acquires the
iterator before asking `Len` for an optional capacity hint, takes `Next`
values in forward order until exhaustion, reverses the saved references,
constructs a new list, and then runs deferred `Done`. A length hint does
not determine the number of yields. Plain strings are not iterable despite having length
and indexed bytes.

The checked materialization carriers are lists, tuples, ordered dictionary
keys, lazy ranges, and string `.elems()` byte views. Dictionary keys come
from the original entry spine in insertion order; values are not read and
the keys are not copied during acquisition. The remaining count is exact
for these cursors, not a host hint. As for `enumerate` and `zip`, at most
**1,024** yielded items may be materialized. Oversized cursors fault after
acquisition and before collecting any elements or allocating a result.
The range size check does not enumerate a range. Optional sets, bytes
views and host iterators remain outside the contract.

Both codepoint views acquire an unguarded cursor at byte zero. Collection
records up to 1,024 forward yields, then tests the frontier for exhaustion
without decoding the next item. On EOF the collector has the complete
sequence; otherwise `.reversedSequentialLimit 1024` returns before result
allocation or decoding yield 1,025. This checked bound counts yields, not
bytes: 1,024 four-byte scalars fit, while malformed bytes can consume the
budget earlier. Go has no corresponding cutoff.

One fresh mutable list is appended to the reached heap on success, even
with an empty or frozen source. Its fields are the actual yielded values
in reverse order: shared objects are not copied. Acquisition and collection
run without user callbacks. The enclosing iterator stack is restored on
both exits, preserving duplicate guards. Read or cutoff faults retain
operand effects and change none of the state reached by the call.
[`Reverses`, `reverses_iff`, `reverses_exact`](../../../Silmaril/Languages/Starlark/Functions/Builtins/Reversed/Thms.lean)
certify the rule, exact heap change, and preservation of the rest of the
state. `reversesRune_trace` additionally identifies the reached forward
prefix and EOF or live frontier; `boundedPrefix_collect` relates that prefix
to the full specification without traversing the unused suffix at runtime.
The model restores the guard stack after reversal and list construction,
not before them. These claims do not identify checked guards or heap layout
with Go's implementation.

`CodepointReversedChecks` and `CodepointReversedFixtures.lean` exercise
malformed and valid inputs, exact-bound success, wider Go, and preservation
of enclosing guards. The counted corpus expression from `builtins.star:77`
and plain-string rejection from `string.star:429` retain their meaning.

## Sorted and callable keys

Default `sorted(iterable[, key, reverse])` uses the standard evaluated and
expanded call operands. It checks at most three positional arguments, then
types of supplied positional parameters, keywords in call order (unknown
names and duplicates included), and finally the required `iterable`. The
keyword spelling `iterable=` is accepted. A supplied `key` must be callable
(`None` is not omitted), and `reverse` must be boolean. No iterator is acquired
on a parameter fault, but effects from operand evaluation survive.

Pinned Go acquires the iterator, defers `Done`, and uses any positive `Len`
only as a capacity hint. It collects forward through EOF before applying a
key, then sorts and constructs the result before deferred `Done`. A key
fault returns earlier and still runs `Done`. The checked counted guard
stays live through key calls, comparisons, and result allocation. Each reached key receives one
positional argument, the original yielded value. Ordinary dispatch binds a
closure in its own frame, prohibits re-entry under the current declaration
set, restores the caller frame on either exit, and keeps the callee's heap
and other reached effects. A direct builtin key also uses ordinary
preparation; its one positional argument cannot itself supply a sort key.
`Builtins.invoke`, the primitive entry point with no closure interpreter,
still explicitly refuses keyed sorting; ordinary language calls support it.

The saved keys decorate the original values without language-level pair
allocations. A key fault skips both the remaining keys and comparisons. If
all keys return, comparisons use their saved values in the **final callback
heap**; later keys can mutate a separate object returned by an earlier key.
Sorting never invokes a key again. The **20-item cap** keeps Go's adjacent
comparison schedule within the pinned toolchain's single stable-insertion
block. A failed comparison behaves like false but records the error; a
later fault can replace it. Descending order swaps comparator operands, so
it preserves each tie class in input order. For counted cursors above 20,
the existing exact-size check stops after acquisition, before collection.
Both codepoint views acquire an unguarded cursor at byte zero. They collect
at most 20 yields in forward order and test for EOF without decoding item
21. Only EOF starts decoration or comparison. A live frontier returns
`.sortedSequentialLimit 20` with the exact pre-sort state. Go has no such
bound: it may call a key, report a key fault, or use `SymMerge` above 20.
The checked runtime does not substitute insertion sort for that schedule.

Success allocates one fresh mutable result list permuting the exact original
references. The checked runtime allocates no sort result on fault or cutoff.
Pinned Go's builtin constructs a list alongside a comparison error, but
Starlark calls do not publish it. Callback allocations and mutations that
occurred before a fault survive, and the
exact incoming iterator stack is restored, including duplicate enclosing
guards. The checked comparator retains its existing carrier and depth
limits. Neither host iterators nor optional sets are added here.

[Stable insertion](../../../Silmaril/Languages/Starlark/Lists/StableSort/Thms.lean) ·
[Bounded collection and decoration](../../../Silmaril/Languages/Starlark/Lists/Iteration/Decorate/Thms.lean) ·
[Keyed exact-state and stability laws](../../../Silmaril/Languages/Starlark/Functions/Builtins/Sorted/Key/Thms.lean) ·
[No-key agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Sorted/Thms.lean) ·
[Pinned Go sorted](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1019-L1087)

`WithSortRunes` and `withSortRunes_trace` record the exact forward prefix,
the EOF continuation or live cutoff, and the reached outcome/state after
retirement. `CodepointSortedChecks` and `CodepointSortedFixtures.lean`
exercise both views, malformed bytes, forward key effects, reverse ties,
exact-cap success, wider Go, and enclosing guard retirement.

Replay the `SortedChecks` and `SortedKeyChecks` modules in
`Silmaril.Languages.Starlark.Frontend.Module`, export the exact UTF-8 bytes
with `lake env lean --run scripts/starlark/frontend/SortedKeyFixtures.lean <output-dir>`
(and `SortedFixtures.lean`), then run the pinned
[Go oracle](../../../scripts/starlark/frontend/inline-def-oracle.go). Corpus
controls include the extracted `builtins.star` `key=len` and `key=lambda`
calls without the test host. The standalone live-guard witness records its
first item then fails on an append to the source list; a post-error observer
can append to that same list after guard retirement.

## Dictionary construction

Default `dict([source], **keywords)` accepts zero or one positional
argument. The ordinary call machinery evaluates and expands all operands
first. The constructor rejects excess positional arguments before reading
the source. It takes a shallow, ordered copy of a dictionary, or consumes
an admitted iterable of two-item iterables. In the latter case it checks
one row's length and key before advancing to the next. An oversized range
used as a pair fails its length check without materialization; an outer
range fails on its first integer row. This adds no new iterable or key type.

`dict` shares the [ordered update rules](#bound-dictionary-update): a
repeated key keeps its first representative and insertion position while
replacing its value. Keyword rows are applied in received order after the
source. A keyword may overwrite a source key; a repeated name among the
keywords (for example, from an explicit keyword and `**mapping`) faults
after the keyword writes. A positional source or row fault takes priority.

The update receiver is private to construction. There are no callbacks
and no language-visible intermediate dictionary. On success the reached
ordered rows are published as a single fresh mutable cell, with the
original key and value references. The source is not changed, even if it
is frozen or being iterated. On failure the constructor publishes no cell
and returns the exact post-operand state. The ordered write prefix is
still represented in the private update derivation. In both cases the
caller's iterator stack, including enclosing guards, is preserved. This
is a checked heap observation, not a claim about Go's temporary allocation
strategy.

[Operational and exact-state theorems](../../../Silmaril/Languages/Starlark/Functions/Builtins/DictionaryConstructor/Thms.lean) ·
[Unchanged-source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryConstructorChecks.lean) ·
[Pinned Go constructor](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L300-L310) ·
[Pinned Go update kernel](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L2409-L2467)

Replay with `lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.DictionaryConstructorChecks`,
`lake env lean --run scripts/starlark/frontend/DictionaryConstructorFixtures.lean <output-dir>`,
and the [pinned Go oracle](../../../scripts/starlark/frontend/inline-def-oracle.go).
The controls include exact corpus calls in `out` assignment wrappers,
an unchanged shallow-copy inventory program, a direct binary-key case,
and invalid argument order.

## Streaming min and max

Default `min(x, key=...)` and `max(x, key=...)` use the ordinary call
binder. One positional operand is an iterable; two or more positional
operands are themselves the sequence, without allocating a tuple.
No positionals faults before keyword checks. Only `key` is accepted, and
explicit `None` is not a callable. Keywords are checked in received order,
before acquiring the source; an empty source never calls the key.

A reached unknown keyword produces `.extremumUnexpectedKeyword` with the
builtin identity and the original name. Explicit `catch` projects the pinned
Go message for ASCII identifier spellings of at most 256 bytes, including
names delivered by `**`. The optional ` (did you mean key?)` suffix is not a
binding rule: only literal `key` is accepted. Under the admitted spelling
profile, folding lowercases ASCII and drops underscores. The suffix is present
exactly when the unit-cost edit distance to `key` is **strictly** less than
`(folded byte length + 1) / 2`. Only folded lengths three through five can
satisfy this test; at most two edits are examined. The rule does not use the
Go message as input. Other name spellings and lengths are still typed but
unprojected, as are unrelated arity, type, expansion and keyword faults.
Go's spelling helper also folds Unicode and compares the resulting UTF-8 bytes.

The [keyword contracts](../../../Silmaril/Languages/Starlark/Functions/Builtins/Extremum/Keyword/Thms.lean)
characterize the bounded edit test, the first unknown keyword after successful
binding of its prefix, and the exact expanded caller state on rejection.
The fault occurs before acquiring an iterator or calling a key; lowering
preserves the reached effects and does not write the destination.

The [pinned Go implementation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L699-L766)
advances once, calls the key once if supplied, and immediately compares the
new key on the left against the saved incumbent key (`<` for `min`, `>`
for `max`). The initial item skips comparison. Later callbacks can mutate
saved key objects: comparison reads the heap after the current callback,
not a snapshot of either key. Only strict improvement replaces the pair.
Success returns the actual first winning item, not its key or a copied
container. Callback and comparison faults stop immediately, with no later
advance or call. The live iterator guard spans the scan; the exact enclosing
stack is restored on success, fault, or cutoff. Reached callback effects
survive and ordinary caller-frame restoration applies.

The budget is **1,024 reached items**, not a length preflight. With an
unvisited tail, the checked scan faults before advancing item 1,025; earlier
key or comparison faults still take precedence. It does not sort, collect
cursor yields, measure the unchecked tail, or allocate a result container.
The cursor uses list/tuple spines, dictionary entry spines with keys
projected on advance, lazy ranges, and string element or codepoint views.
`SequentialCursor` lifts the existing counted step and exhaustion tests
unchanged, or uses the canonical rune step and tests the byte offset against
the source size without decoding. At visit 1,024 a multibyte input may have
consumed more than 1,024 bytes; only a remaining yield triggers cutoff.
Each rune step advances one to four bytes, and the separate visit budget
counts reached keys (including a faulting key), not bytes. No bound is added
to Go, which can reach a key beyond the checked cap. Comparisons use the
existing checked order at depth 10. Plain strings are not
iterable. Sets, bytes and host iterators are not added by this
contract. The primitive builtin interface without a closure interpreter
explicitly refuses callable-key invocations; ordinary source dispatch admits
them through `denoteUnary`.

`ChoosesExtremum`, `ScansExtremum` and `Extremizes` give independent step
rules for strict selection, immediate faults, and a cutoff with no next
step. `scansExtremum_iff` and `extremizes_iff` identify the exact outcome,
including state. `scan_visits_prefix` bounds the ordered trace by the visit
budget, `scan_reference` certifies a reached representative, and
`scan_exit_state` accounts for state changes by the last reached callback.
`identityExtremum_state` proves the unkeyed scan leaves the entire state
unchanged. `extremum_iterators` certifies exact stack restoration. The ordinary builtin
agreement and lowering theorems apply to reached keys. The codepoint source
controls test raw slices, first ties, reentrant cursors, a live outer guard,
key and comparison faults, exact exhaustion and the first unvisited item.
[Sequential contracts](../../../Silmaril/Languages/Starlark/Lists/Iteration/Sequential/Thms.lean) · [Extremum contracts](../../../Silmaril/Languages/Starlark/Functions/Builtins/Extremum/Thms.lean) · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/CodepointExtremumChecks.lean)

## Bound dictionary get and clear

`get` accepts one or two positional arguments. Call preparation evaluates
the receiver, key and any supplied default in order. It rejects keywords
before arity, then reads the live dictionary and validates the key. The
canonical key-code lookup yields the stored value on a hit, including a
stored `None`. A miss yields the supplied default or `None`. An unhashable
key fails even in an empty dictionary. The returned value or default
retains its references, and the lookup preserves the reached store.
[Canonical lookup rules](../../../Silmaril/Languages/Starlark/Lists/Comparison/Operational/Defs.lean) · [Builtin agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`clear` accepts zero arguments and returns `None`. It checks frozen status
before active iterators even when the dictionary is already empty. A
successful call empties the existing receiver cell, so saved receivers and
their aliases see the same update and can use the dictionary again.
Publication follows the receiver edge through either bound method.
`dictClears_iff_clearDict` gives the complete guarded update, and
`dictGets_iff_getAt` relates each lookup result and its exact state.
[Guarded edit theorem](../../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [UTF-8 entry point](starlark-frontend.md#bound-dictionary-get-and-clear)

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
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMethodChecks.lean)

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
[UTF-8 entry point](starlark-frontend.md#bound-dictionary-snapshots) · [Builtin agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`snapshots_iff_snapshotAt` proves exact agreement with the read and
allocation rules. `snapshots_layout` identifies the fresh list address,
the consecutive pair cells for items, and the preserved old heap.
`SnapshotLayout.after_edit` preserves those cells across a successful edit
of the pre-existing receiver, so replacements, insertions and clear leave
snapshot membership and order intact. Later edits to a shared child still
follow its original heap address. Materialization follows the existing
list and tuple allocation policy.
[Proofs](../../../Silmaril/Proofs/Languages/Starlark/Functions/Builtins/Snapshots.lean)

The pinned spec and Go both use fresh ordered lists. The same-source
CPython controls explicitly convert the views with `list(...)` for shared
observations. The separate unconverted control sees an insertion through
all three CPython views, while the Starlark snapshots keep two members.
The snapshot agreement concerns the internal Lean heap. These controls
compare source-visible behavior.
[Pinned spec on keys][spec-dict-keys] · [Pinned spec on values][spec-dict-values] · [Pinned spec on items][spec-dict-items] · [Pinned Go ordered rows][go-dict-ordered] · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionarySnapshotChecks.lean)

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
[Ordered rule and agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

`setdefault` validates the key and looks it up before any mutation guard.
A hit returns the original value and leaves the table untouched. A miss
checks the guards, appends the new key and default in insertion order,
and returns that same value reference. An omitted default inserts
`None`. Both methods share the ordinary freeze edge for a bound receiver.
[UTF-8 entry point](starlark-frontend.md#bound-dictionary-pop-and-setdefault) · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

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
[Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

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
[Independent rules and exact agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

The pinned spec specifies first-in selection. Pinned Go checks for an empty
table first and deletes by hashing and comparing the selected key again. The
canonical path removes the selected row directly. The deep tuple key control
therefore returns the pair in Lean and reaches a comparison-depth error in Go.
CPython removes the last inserted row, permits the tested removal during
iteration before an immediate break, and raises `KeyError` on an empty table.
[Pinned spec][spec-dict-popitem] · [Pinned Go][go-dict-popitem] · [Source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMutationChecks.lean)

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
[Operational agreement](../../../Silmaril/Languages/Starlark/Functions/Builtins/Thms.lean)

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
[UTF-8 source controls](../../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryUpdateChecks.lean)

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
Other pending pinned universal functions are `bytes`, `dir`, `getattr`,
and `hasattr`. Sets and native `print` remain optional. Larger inputs to `sorted` or `reversed`, and more than
1,024 visits by `min` or `max`, are also open. The coverage guide lists the remaining methods.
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

[Lean fixtures](../../../Silmaril/Languages/Starlark/Functions/Builtins/Checks.lean) · [Go call and constructor fixtures](../../../examples/starlark/builtins/check.go) · [Go magnitude and truth fixtures](../../../scripts/starlark/builtins/check.go) · [Go binary64 controls](../../../scripts/starlark/binary64/check.go)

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
[go-write-value]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1407-L1507
[go-list-string]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L985
[go-tuple-string]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L1166
[go-print]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L798-L822
[go-int-float]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L207-L236
[go-decimal-dispatch]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoa.go#L106-L235
[go-decimal-tie]: https://github.com/golang/go/blob/go1.25.14/src/strconv/decimal.go#L335-L357
[go-decimal-exponent]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoa.go#L381-L418
[go-ryu-shortest]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoaryu.go#L227-L364
[go-shortest-fallback]: https://github.com/golang/go/blob/go1.25.14/src/strconv/ftoa.go#L236-L378
