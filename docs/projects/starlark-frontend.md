# Starlark source frontend

This frontend reads a scalar subset of the [pinned Starlark core
profile](starlark.md). The source specification is Bazel's [Starlark Language
Specification][spec] at `c0af0ea03dc90d3bbc021394b693e6957cc15030`. The SHA-256
of raw `spec.md` is
`9e1e2b52717512968270bc99ca79aa8c9014df99a9befd0b47eed59c7c848597`.
The parse oracle uses [starlark-go][go] at
`4f4267fb140d1e8b91c9bce55cee2f809e8840dd`.

## Lean entry points

- `Frontend.lexUtf8` and `Frontend.lex` produce spanned tokens for logical
  lines. The byte entry point rejects ill-formed UTF-8 and highlights the first
  byte of the bad sequence. Positions use zero-based byte offsets and one-based
  lines and Unicode scalar columns in the original input. A tab occupies one
  source column. [Lexer](../../Silmaril/Languages/Starlark/Frontend/Lexer/Defs.lean)
- `Frontend.parseModuleUtf8` and `Frontend.parseModule` retain top-level
  statement spans. `ParsedModule.toSourceStmt` sequences the existing scalar
  AST in source order, with `pass` for an empty module. `Starlark.runModule`
  resolves and denotes that AST in the closed scalar environment. The module
  example evaluates `out = -1` through arithmetic, a conditional, and an untaken
  error branch. [Lean checks](../../Silmaril/Languages/Starlark/Frontend/Checks.lean)
- `Frontend.parseFunctionUtf8` and `Frontend.parseFunction` accept a file
  containing one `def` with required positional name parameters and a
  multiline suite. They return its name, ordered parameters, function span,
  and located direct body statements. `ParsedFunction.toSourceStmt` lowers
  branches and returns to the existing scalar body AST. Pass that AST and
  already bound globals and parameters to `Starlark.runFunctionBody`.
  [Parser](../../Silmaril/Languages/Starlark/Frontend/Defs.lean)

```starlark
def pick(flag):
  if flag:
    if (1 +
        2) == 3:
      return 8
    else:
      return 0
  else:
    return -1
```

The nested-suite fixture evaluates this body with `flag` bound to `True` and
`False`, yielding `8` and `-1`. It also exercises CRLF, Unicode comments, and
explicit line joining. A smaller multiline function with two open levels at
EOF has a kernel-checked text-to-denotation example. The existing soundness
proofs still begin at the resolved scalar AST, and static and dynamic failures
retain their existing types. Parser soundness and completeness remain open.
[Lean checks](../../Silmaril/Languages/Starlark/Frontend/Checks.lean)

## Opt-in identifier policy

`Frontend.IdentifierProfile.pinnedGo` admits `assert` as an ordinary ASCII
identifier, like the [pinned Go scanner][go]. Use `Frontend.lexUtf8With`,
`parseModuleUtf8With`, `parseFunctionUtf8With`, or `parseFileUtf8With` for source
intake, and `Frontend.Module.parseUtf8With` / `runUtf8With` for normalized
modules. `Frontend.Module.Loader.prepareWith` / `loadUtf8With` apply the same
policy to every entry of a caller-supplied finite text graph. This also applies
to the local identifier and quoted export of a renamed `load`; the usual
binding and private-export checks still apply. `isAsciiIdentifierWith` exposes
the same spelling policy. The original entry points (including
`isAsciiIdentifier`) retain the legacy policy. This setting is independent of
resolver options such as `set`.

[The refinement theorems](../../Silmaril/Languages/Starlark/Frontend/IdentifierProfile/Thms.lean)
state that successful legacy lexing, file parsing, and normalization retain their
exact results and spans, and that both policies have the same run result on such
normalized input. A previously refused spelling can expose a later diagnostic.
This policy does not provision loaders, add attributes, or enable non-ASCII
identifiers or tab indentation.

On the pinned Go `starlark/testdata/bytes.star`, this policy lexes the entire
file in Lean. With the stock postfix grammar, whole-file parsing stops at the
dot in `assert.eq` (`10:7`, bytes `[307,308)`); the first `assert.fails` is on
line 16. The unchanged prefix through line 9 normalizes and reaches an
unavailable `assert.star` at initialization with no catalog.

## Opt-in postfix field syntax

The module postfix parser already accepts stock selectors both as bare values
and as callees, including in expression statements. By default it rejects a
name absent from the selector table at the dot. `parseFileUtf8WithFields`,
`Frontend.Module.parseUtf8WithFields`, `runUtf8WithFields`, and the finite
loader's `prepareWithFields` opt into ASCII field names outside that table.
They take an explicit identifier policy independently. The parser only retries
an attribute refusal, reusing the same spanned tokens with the extended
postfix rule. Accepted stock syntax is not reparsed.

Both variants produce the same selection and call ASTs and use the ordinary
resolver. A stock selector still binds its existing method on a supported
receiver. An unbound name records its spelling and evaluates its receiver
once. A module object reads the named member (even when the spelling is also
a stock selector). Other receivers report `missingAttribute` for an unbound
selector. A receiver fault or lookup fault retains the reached state and
precedes all call arguments and spread expansion. The syntax opt-in does not
itself provision hosts or add spelling suggestions, non-ASCII selectors or
field stores. [Refinement and reached-state proofs](../../Silmaril/Languages/Starlark/Frontend/Module/PostfixFields/Thms.lean)
check the exact shared results and the unbound-call frontier.

With the identifier and postfix opt-ins, the original `bytes.star` parses
(97 commands), resolves, and reaches the line-3 load without running a field
call. The prefix through line 9 reaches the same load.

## Plain field stores: separate intake and execution opt-ins

`parseFileUtf8WithFieldStores` admits `receiver.field = rhs` at module level
and in function suites, under the supplied lexical and postfix profile. Use
`unboundFields := true` for names outside the stock selector table. Already
accepted files keep the exact same located AST. The new node retains the
receiver and RHS once each and the original dot and name token spans; the
final selector is not a field read. Field augmentation, grouped whole targets,
and field targets inside destructuring are not admitted by this option.

`Frontend.Module.parseUtf8WithFieldStores` places the RHS and receiver as
separate expressions and retains their original spans, along with the whole
statement, dot, and selector spans. A field-store node contributes no local or
global binding. The lexical elaborator checks the RHS then the receiver, once
each in the same lexical context, threading the declaration table in that
order. It never looks up the selector as a variable. Ordinary operand lexical
errors are returned unchanged. With `Lowering.Resolve.Profile.fieldStore`
disabled (the default), module and suite compilers still return
`unsupportedFieldStore` with the original site once both operands resolve.
Enabling it emits a real store with that site. It does not enable field-store
intake, adopt a host capability, or change another module's profile.
[Resolution theorems](../../Silmaril/Languages/Starlark/Modules/Resolve/FieldAssignment/Thms.lean)
state the operand sequence and disabled rejection.

As in pinned Go, the statement evaluates the RHS once, then the receiver
once, on the reached state. An operand fault prevents dispatch. Dispatch
reads the receiver's live cell, rather than looking up the existing field or
using a receiver snapshot. Successful dispatch replaces or adds one field at
the same address, so an alias sees the stored value itself. A rejected write
leaves the reached heap alone, not rolling back either operand's effects.
The staged implementation retires its private bindings without rolling back
heap changes or print/report events. See the [execution and storage theorems](../../Silmaril/Languages/Starlark/Functions/FieldAssignment/Thms.lean).

On unchanged separator-aware `function.star.01`, default intake still stops
at `85:6`. Field-store intake alone still stops at unbound `hasfields` in
command 35, and admitting the constructor without write emission still
refuses command 36. With both resolution opt-ins, all 50 commands compile,
including `hf.x = [len]` at `85:1`, bytes `[2647,2659)`, dot `[2649,2650)`.
Standalone, cold, and warmed Lean runs with the real `assert.star` producer
and default rendering retire **10/50** commands and stop at `str(outer)`
(command 11, line 27, `[663,704)`). Explicitly enabling
[callable rendering](#opt-in-callable-rendering) on the same source advances
all three routes to **21/50**. The further [frozen-list indexed-write opt-in](#opt-in-frozen-list-indexed-write-diagnostic)
lets `assert.fails(sq2, "frozen list")` catch the actual write refusal, moving
all three routes to **23/50**. Command 24 (`assert.fails(lambda: fib(10), …)`,
line 55, `[1244,1308)`) reaches the typed `recursiveCall 10` rejection.
The further [re-entry diagnostic opt-in](#opt-in-caught-re-entry-diagnostic)
lets the stock handler catch the direct, lambda, and indirect re-entry
faults. All three routes retire **48/50**, including the real constructor,
field write, and subsequent `hf.x[0]("abc")` assertion. Command 49 at
`114:1 [3151,3196)`, `closures = set(["".count for _ in range(10)])`,
stops with `.setKeyProfile` for a bound string-count method. Pinned Go
completes the unchanged chunk with its genuine test harness. Bound-method
identity and hashing, the provider's special binary addition, and the
eighth chunk's explicit recursion option are separate.

### Opt-in host-object constructor and reads

The pinned Go provider is [`newHasFields` in `starlark/eval_test.go`](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval_test.go#L236-L297).
It accepts no expanded positional or keyword arguments and creates a fresh,
truthy, unfrozen identity with an empty field map. Both its type and its
representation are `hasfields`. Reads return stored values unchanged;
absent fields return no value to the generic attribute dispatcher, which can
suggest an existing name. `AttrNames` is sorted. Writes check frozen state
first, reject names beginning with `no`, and otherwise insert or replace a
field on that same object. Freezing is idempotent and recursively freezes
stored values. Go also hashes the object to `42` and supplies a test-only
binary `+` implementation involving lists.

Lean admits the constructor through a per-entry resolution profile, after
lexical bindings; it is neither a default builtin nor a capability granted
by a load label. Successful construction appends one tagged heap cell;
aliases keep the same address. Reads, `type`, and checked representation
use the live tag or field. Missing reads from a fresh object and rejected
arguments have typed faults with the pinned Go message. The existing
publication walk freezes these objects and follows their field references.
The historical `moduleObj` value constructor is shared as a reference;
modules keep their own cell tag and behavior. See the
[allocation and read theorems](../../Silmaril/Languages/Starlark/Functions/Builtins/HostObject/Thms.lean).

### Checked writes to the test provider

Only the live `hasFields` cell is settable. As in pinned Go's `HasSetField`
dispatch, a list or ordinary module is rejected as a receiver. For this
provider the forbidden prefix is **`no`**, case-sensitive, not `x`: both
`x` and `xyz` are accepted. A frozen provider rejects first with
`cannot set field on a frozen hasfields`, including for a `no` name. An
unfrozen `no` name reports `no .NAME field`, optionally with Go's spelling
hint (ignore underscores and ASCII case, use byte edit distance, prefer the
first sorted name at the best strictly admissible distance). The store accepts
at most 128 fields per object and ASCII identifiers of at most 64 bytes.
These Lean-only bounds and malformed heap references produce typed model
faults instead of Go messages. Nonempty-host *read* spelling hints, hashing
and key use, and the provider's special binary `+` remain outside this slice.

Reached freeze controls use the real Go `assert.star` `freeze` function.
Within the existing Lean explicit-freeze bounds, freezing an object reaches
children installed by field writes, and a subsequent write checks the live
frozen bit even if the receiver froze itself during evaluation. The ordinary
Lean publication walk follows field edges on successful publication. Go's
`ExecFileOptions` calls `globals.Freeze()` even after an evaluation error;
Lean's failed initialization does not publish or perform that extra freeze.
Separate Go control observations use `Program.Init` to compare reached values
and events *before* that postprocessing, not to claim general publication or
freeze parity.

## Opt-in pinned Go indentation

`lexWithIndentation` and `lexUtf8WithIndentation` take an independent
`IndentationProfile`. Complete files can use `parseFileUtf8WithProfile`,
`Frontend.Module.parseUtf8WithProfile` / `runUtf8WithProfile`, or the finite
loader's `prepareWithProfile`. The `FileProfile` defaults to the legacy
identifier, space-only layout, and stock postfix policies. The finite
loader applies the explicit profile to the original bytes of each supplied
entry; it does not change label resolution or provide host names.

The pinned Go scanner adds `8 - (rawColumn - 1) % 8` for a leading tab.
`rawColumn` advances by one per source character, so two leading tabs
have width 15, not 16. A leading space contributes one. This width selects
indentation levels, but never replaces source columns or byte offsets.
Blank and comment-only lines do not touch the stack. Mid-line, delimited,
and explicitly continued whitespace retain the existing treatment. A
mismatching dedent is detected before scanning the first token on that line.
[Theorems](../../Silmaril/Languages/Starlark/Frontend/Indentation/Thms.lean)
check the width rule and retain exact successful space-only lexer, parser,
module and finite-graph results (including source spans and runtime state).
This setting does not widen other lexical or grammar rules.

With the three `FileProfile` opt-ins, but without quoted-default admission,
the untouched `bytes.star` and its prefix still reach
the line-3 load with no catalog. Supplying the exact pinned producer
`starlarktest/assert.star` moves producer intake past tab indentation
(`17:1`, bytes `[668,669)`): Lean lexes all 324 tokens, then refuses the
quoted default `"assertion failed"` in `_true` (`28:23`, bytes `[991,1009)`).
The whole producer therefore has not normalized or reached host resolution
in Lean. Its unchanged prefix through line 22 does normalize and fails
resolution at `_floateq`, the same missing host name as in pinned Go without
predeclareds. Go without a loader stops at the load in both consumer inputs;
with the actual stock `starlarktest` loader and reporter both execute
successfully. No stock-harness execution in Lean is claimed.

## Opt-in quoted definition defaults

`parseFileUtf8WithQuotedDefaults`, `Frontend.Module.parseUtf8WithQuotedDefaults` /
`runUtf8WithQuotedDefaults`, and the finite loader's `prepareWithQuotedDefaults`
compose with an explicit `FileProfile`. The existing entry points do not
change. The parser retains all successful profile parses unchanged. On a
quoted-literal refusal it retries on the same tokens, allowing a directly
quoted ordinary text or bytes token as the whole default of a named `def`
parameter. The next token must be `,` or `)`. Grouped or compound quoted
expressions gain no new admission, existing call and comprehension defaults
keep their own rules, and lambda headers and load strings do not change.

The default records a `CallOperand` with the literal's original byte span;
the parameter span ends at that literal, before the delimiter. Text uses the
existing plain/decoded string rule, preserving canonical UTF-8 and NUL. Bytes
retain their exact payload, including non-UTF-8, without text transcoding.
Lexical faults still precede header checks. The header parser checks duplicate
names before accepting that parameter's default, and normalized validation
still rejects a required positional parameter after an optional one. Required
keyword-only parameters can coexist with optional ones.

Normalization uses the ordinary expression placement path for positional
then keyword-only defaults. The resolver uses the defining environment;
definition execution evaluates and saves defaults before publishing the
closure. Calls use saved values only for omitted arguments, after explicit
positional and keyword binding. The opt-in adds no new runtime default class
or arbitrary-expression evaluation. The
[checked refinement](../../Silmaril/Languages/Starlark/Frontend/Module/QuotedDefaults/Thms.lean)
retains accepted normalized files, exact run results and prepared catalogs;
it also checks literal lowering and exact closure creation for ordered quoted
constants with no state effects from evaluating the constants themselves.

With this additional opt-in, the unchanged pinned `starlarktest/assert.star`
parses and normalizes all nine commands. `_true`'s `msg` default is ordinary
text `assertion failed` at `28:23–41` (bytes `[991,1009)`). The first reached
failure is now **resolution**, not a frontend refusal: `_floateq` is undefined
without host bindings, as in pinned Go (`19:13`). The finite catalog with
this exact producer as entry 0 fails there before consumer execution. Without
that entry, `bytes.star` still stops at the load. This does not supply any
predeclared host names or run the stock Go assertion harness in Lean.

## Explicit host capabilities

The lexical resolver's existing predeclared scalar constants and builtin
names are not an application environment. A `Modules.Catalog` supplies
already published values to `load`, and the finite loader links source
entries with caller-supplied label tables; neither makes callable names
available while resolving a producer. Use `Lowering.Resolve.Profile.host`
for a finite list of `Lists.HostBuiltin` capabilities. The default list is
empty. Lexical bindings and scalar constants still take precedence, and a
capability resolves at its canonical source name only. It embeds a closed
builtin value, not a capture, a name-only exception, or a host callback.
`Loader.prepareConfigured` takes the quoted-default file profile and a
resolve profile per explicit source entry. Imports do not inherit a
producer's predeclared names, although a published resolved function can
retain its own builtin operands. The caller still supplies every load label.

The `.floatEq` capability is exposed at
`_floateq` when supplied; the builtin's displayed name is `floateq`. It
rejects keywords before arity and arity before the two positional type
checks. Only actual floats are accepted. Two NaNs compare true; one NaN
compares false; the signed zeros compare true. Otherwise equality or raw
adjacency under wrapping `UInt64` addition suffices. Thus each sign's last
finite encoding neighbors its infinity. This is not a monotone bit-distance
across signs. The operation leaves all state reached by call operands intact.
[Checked outcomes](../../Silmaril/Languages/Starlark/Functions/Builtins/FloatEq/Observation/Thms.lean)
and the error-text projection concern this capability, not stack traces or
failures during general argument evaluation and expansion.

### Explicit report payloads

`.report` makes the callable `error` available in that entry. An observer
must separately supply `State.reports := some #[]` (or a previously reached
trace), for example in the runtime of the session passed to `Prepared.load`.
Having a sink does not grant a resolver name, and having the name does not
install a sink. The default state has no sink.

The builtin checks the number of **positional** arguments after ordinary
call preparation. Exactly one is required. It ignores the expanded keyword
values, but their evaluation and expansion still run and may fault before
the builtin. Ordinary strings, including non-UTF-8 strings, contribute their
exact bytes. Other admitted values use the checked `repr` renderer on the
reached heap, not `str` or an address kept for later rendering. One successful
report appends that byte snapshot and returns Starlark `None`. Earlier events
survive a later expression, function or module failure; frame and iterator
restoration do not roll back the trace. The lowering simulation compares
it exactly, even when compiler scratch bindings are projected out.

The sink is finite (1,024 events and at most 65,536 bytes per new event,
with the existing repr depth and work bounds). Rendering faults precede a
missing or full sink; neither emits an event. A missing sink gives a checked
Lean fault, whereas Go's `GetReporter` panics on that path. This models the
**body** of the Go report, not `Error: ` or the formatted traceback. Go
copies the enclosing call stack, drops the receiving builtin frame, and
formats function names and current source positions before appending the
prefix and body. Calling it directly from Go has no enclosing stack. Lean
does not synthesize frames or predict a reporter's presentation. Binary,
function and cyclic-container representations outside the existing checked
renderer still fault rather than silently approximating the Go report.
See the [report outcome contract](../../Silmaril/Languages/Starlark/Functions/Builtins/Report/Thms.lean).

### Explicit zero-argument `catch`

Supplying `.catchError` exposes `catch`, without installing a reporter or
any other host name. After ordinary call operands and spreads have been
processed, it admits one required callable `fn`, positional or keyword.
Excess positionals and the positional type check precede ordered keyword
checks. The validation distinguishes duplicate, unknown, ill-typed and
missing arguments. An operand, expansion or intake error never invokes
the callback or becomes a return value of the surrounding `catch`.

Callback entry is ordinary `prepareExpanded` with empty actuals, including
reached closure identity, capture/default binding, and the shrinking set
of available declarations. Calls made inside reached closures are ordinary
full calls; a directly reached builtin gets no arguments to invoke another
callback. The primitive-only dispatch used by sort/extremum keys still
does not enter a valid `catch(fn)` there. No new recursion or work budget
is installed. A successful callback returns `None` through `catch` whatever
its result. A callback error returns body bytes only when the error carries
enough information for the checked diagnostic projection. The callback's
reached heap and reports survive either outcome; the boundary restores the
guards and checked closure dispatch restores bindings and slots, including
scratch. An outer continuation observes both the returned value and the
reached effects.

The projection includes the existing body of `fail`, the host argument
errors for `catch` and report arity, checked binary construction, element,
membership, `ord` length and subscript bounds errors. For a binary bounds
fault, the typed constructor records the original signed integer and the
reached byte length. Negative indices are normalized only for the bounds
test, not for display. At length zero the diagnostic is `index i out of
range: empty bytes`; otherwise it is `bytes index i out of range [-n:n-1]`,
with evaluated integer endpoints. Conversion overflow and noninteger
operands are separate faults; generic index faults reveal no receiver and
remain unprojected. Ordinary `+` on a bytes value and an ordinary or raw
string is still invalid. Only that strict operator with those evaluated
kinds supplies `.bytesTextAdd`, distinguishing the two orientations. `catch`
projects it to `unknown binary op: bytes + string` or
`unknown binary op: string + bytes`, without inspecting payloads or source
locations. Generic scalar type faults, mixed augmentation, item assignment
and binding faults remain unprojected; there is no fallback to Lean `repr`.
See [mixed-addition preservation](../../Silmaril/Languages/Starlark/Functions/BytesTextAdd/Thms.lean).

For `//`, a reached numeric zero divisor projects to `floored division by
zero`, the exact message shared by the four int/float operand pairings in
[pinned Go](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L952-L988).
This includes positive and negative floating zero. An earlier operand,
operand-type, or integer-to-float overflow fault is not converted into a
zero-divisor fault. Short-circuited operations do not reach the check. This
projection does not cover `/` or `%`; arithmetic and bounds are unchanged.
The [floor-division contracts](../../Silmaril/Languages/Starlark/Functions/FloorDivisionZero/Thms.lean)
identify the exact reached state under denotation, direct execution and
staging. A failing assignment leaves its destination unchanged while
retaining reached operand effects.

Implementation limits, unavailable reporter, recursive-call refusal and
unsupported inputs are propagated as faults. Delivered diagnostics are
bounded by the existing 65,536-byte output cap and may be raw ordinary
strings; no stack traceback is included. See the [catch outcome contract](../../Silmaril/Languages/Starlark/Functions/Builtins/Catch/Thms.lean).

### Explicit checked `matches`

The per-entry `.matches` capability supplies `matches(pattern, str)`. Both
required parameters accept positional or keyword ordinary strings, including
raw ordinary strings but not `bytes`. The normal operand and expansion
pipeline runs first. After expansion, excess positionals win over type
checking, positional types are checked left to right, then keywords in
reached order (unexpected name, duplicate or type as applicable), then
missing parameters in declaration order. Compilation follows successful
binding. The builtin makes no further calls and leaves the entire reached
state unchanged on either outcome.

The admitted regexp grammar is a concatenation of Unicode literal runes,
dot (any rune except LF), ASCII punctuation escaped with a backslash,
and `\a`, `\f`, `\n`, `\r`, `\t`, `\v`. A piece can have `*`, `+`, or `?`,
optionally followed by the lazy `?`; greediness cannot change this Boolean
observation. The empty concatenation is admitted. Unescaped `^` and `$`
are allowed only at the outer start and end, respectively, and `$` requires
the actual end (not before a trailing newline). Otherwise matching searches
over all rune boundaries, including end of input. Grouping, alternation,
classes, counts, flags, and other escapes/anchors are outside this fragment.
The pattern must be valid UTF-8; the subject cursor converts each malformed
byte to a separate U+FFFD, as Go regexp input does. NUL is an ordinary rune.

The reusable [linear regexp checker](../../Silmaril/Semantics/Accept/LinearRegex/Thms.lean)
proves that its suffix table decides the word-splitting language, not a
backtracking search. Each piece adds one pass through the subject. The host
checks at most 256 pattern bytes and then (after compilation) 4,096 subject
bytes. Recognized invalid regexp syntax, unsupported syntax (which may also
be malformed outside the admitted fragment), and model limits are separate
typed faults. This is not an implementation of every Go parser diagnostic:
UTF-8 validation covers the whole pattern first, invalid syntax is classified
rather than rendered, and `catch` does not promise to deliver these new faults
as Go text. See the [checked call contract](../../Silmaril/Languages/Starlark/Functions/Builtins/Matches/Thms.lean).

### Explicit recursive `_freeze`

A source entry with `.freeze` can read `_freeze`, displayed as builtin
`freeze`. There is no unqualified `freeze` capability; the stock producer
binds that name itself. After the usual operand evaluation and expansion,
any keyword is an error before positional arity; exactly one positional
value is required. Success returns that same value and identity, not a
copy of its object graph. An immediate immutable value has no outgoing heap
edge. A bound mutable method has its receiver as a root.

The existing [heap freeze reachability](../../Silmaril/Languages/Starlark/Lists/Freeze/Defs.lean)
handles the one root with a finite marked set. Marking an address removes it
from the unvisited set before its outgoing edges become eligible, so aliases
and cycles through mutable containers keep their original addresses. Tuple
members, dictionary keys and values, set members, closure defaults and local
capture cells are visited; module/global slots are not captured roots. As in
Go, a list, dict or set already frozen on entry stops traversal through that
object. A tuple, function or capture cell is still traversed, including a
rebound local or a function's mutable defaults. This differs from the existing
all-global publication operation, whose mode and behavior are unchanged.
The finite model does not assert Go termination on cycles through only
unguarded function/tuple/capture carriers, nor model foreign Go values.

The heap limit (128 cells) and field limit (1,024 fields) conservatively
bound the current saturation engine for an explicit heap root. These
checks include unrelated cells/fields, leave the reached heap untouched on
refusal, and do not apply to immediate immutable roots or publication. The
checked [call contract](../../Silmaril/Languages/Starlark/Functions/Builtins/Freeze/Thms.lean)
preserves non-heap state, all key observations, addresses and contents. It
sets only the prescribed frozen flags. A subsequent edit uses the existing
operation's ordering; e.g. frozen dict insertion precedes key hashing and
list/dict/set mutation guards prefer frozen over active iteration, while
list item assignment still checks its index before trying the edit.

### Explicit `module` objects

An entry with `.makeModule` in its resolve profile can access `module`. It is
not a default binding. After the existing argument evaluation and expansion
(`**` validation before `*`), it requires exactly one positional ordinary
string, accepting raw bytes of an ordinary string but not a `bytes` value.
Keywords are fields, including `name`. At most 128 expanded keyword entries
are admitted; a repeated name introduced by `**` keeps the last value.
Existing restrictions on valid UTF-8 keyword names and source selector
syntax still apply.

Each successful call adds one fresh heap identity with immutable field
storage. Lookup returns the stored value unchanged, including its closure's
linked declaration and captures. Member names are sorted; the runtime API
`Heap.moduleAttrNames` does not imply a new `dir` builtin. Objects are truthy,
not iterable, indexable, orderable, callable or hashable, and equality uses
identity. `str` and `repr` render only `<module "…">` using the pinned Go
quote rules and the existing render bounds. Member objects remain mutable
until the ordinary publication or explicit freeze rules reach them; module
objects add their members as graph edges and are not explicit-freeze
barriers. Neither the finite load graph nor its export table changes.
[Construction, ordered fields and lookup](../../Silmaril/Languages/Starlark/Functions/Builtins/ModuleObject/Thms.lean)
are checked independently of the frontend.

### Pinned assertion host audit

The original Go `starlarktest.LoadAssertModule` supplies six builtin values:

| Source name | Go operation and effect |
| --- | --- |
| `_floateq` | Two actual floats; pure comparison as above. |
| `error` | One positional value, converted via string-or-`String()`; report with the current call stack minus the builtin frame on a configured thread reporter, then return `None`. The implementation does not unpack its keywords. |
| `catch` | Unpack callable `fn`, call it with no arguments on the same thread; keep reached effects and return an evaluation error's text (not its traceback), or `None`. |
| `matches` | Unpack `pattern` and `str`, apply Go regexp matching, return a Boolean or regexp error. |
| `_freeze` | `freeze`: reject keywords, take one positional value, recursively freeze it and return that same value. |
| `module` | Make a named module value from one positional ordinary string and a keyword member map. |

Go's `starlarkstruct.Module` is a truthy, unhashable carrier of type `module`,
with representation `<module "assert">`, member lookup and sorted attribute
names, and recursive freezing of members. The `assert` export holds six
Starlark functions (`contains`, `eq`, `fails`, `lt`, `ne`, `true`) and the
reporter builtin (`fail`). A separate `freeze` global aliases `_freeze`.
This carrier is distinct from a published `load` catalog entry.

All six host names are needed to resolve the unchanged producer. In the
successful unchanged `bytes.star` run, construction calls `module` once;
negative tests reach `catch` and `matches` twelve times each. `_floateq`,
`error`, and `_freeze` are not invoked. With no loader the consumer stops at
line 3. With an explicit unprovisioned producer, preparation stops at
`_floateq`; when supplying only `.floatEq`, it instead stops at `error`
(pinned Go `20:3`). Supplying `.report` as well advances to `catch`
(Go `42:11`); adding `.catchError` advances to `matches` (Go `45:14`), and
adding `.matches` advances to `_freeze` (Go `48:10`). Adding `.freeze`
advances to `module` (Go `50:10`). These failures are before producer
initialization or consumer execution. With all six capabilities on the
unchanged producer only, Lean prepares both original files, publishes
`freeze` and `assert`, and reaches actual `bytes.star` execution through the
finite loader. Fresh and cached-producer runs both pass the five original
`repr` assertions (`bytes.star:58–62`) and all three original
[byte-order assertions](starlark-lists.md#direct-byte-ordering) (`70–72`)
through `_lt`. Both runs complete the [binary-key dictionary commands](starlark-lists.md#direct-binary-keys)
at lines 75–78, retaining `hello: 1` and `goodbye: 3` in that order. Both
complete the four [public binary hash](starlark-builtins.md#binary-hash)
assertions at lines 81–84 and the index assertions at 87–88. The original
`goodbye[100]` callback (`89:22`, bytes `[2709,2721)`) now produces
`.bytesIndexRange 100 7`. `catch` projects that evidence to `bytes index
100 out of range [-7:6]`, so the unchanged `assert.fails` at `[2688,2738)`
completes. Both routes continue through slicing, membership, ordinal,
concatenation and lexical bytes augmentation. The original `assert.fails`
callbacks at `139:22` (`[4416,4429)`) and `140:22` (`[4491,4504)`) now also
complete, using the typed mixed-addition diagnostic for each orientation.
Both original [bytes repetition assertions](starlark-lists.md#direct-bytes-repetition)
then pass at `143:11` (`[4579,4590)`) and `144:11` (`[4628,4639)`). Both
routes continue through the original [bytes view assertions](starlark-builtins.md#bound-bytes-elems-view)
at lines 147–153, including the lookup at `147:16` (`[4743,4754)`) and the
`bytes(hello.elems())` round trip. The final callback's store on line 157
(`[5232,5248)`, bracket at `157:11`) produces `.bytesAssignmentTarget`.
The explicit `catch` host projects `bytes value does not support item assignment`,
so the original `assert.fails` at `159:1` (`[5250,5304)`) now completes.
All twelve original callback assertions pass. Both Lean loader routes now
finish the unchanged file, publish eight consumer globals, freeze the ordered
bytes-keyed dictionary, cache the producer and consumer, and emit no reports.
Pinned Go likewise completes the file. There is no later executable command
in `bytes.star`; this is not completion of the full Starlark corpus. Bracketed
defaults and general iterable consumers remain separate.

## Module initialization

`Frontend.Module.parseUtf8` and `Frontend.Module.parse` lower complete files
to located `Modules.Resolve.Command`s. The module profile accepts top-level
scalar assignments and expression statements, multiline `def` declarations
with positional and keyword-only parameters, a named positional collector,
and scalar or direct-call defaults, postfix call
assignments and expression statements, and leading load statements. Top-level name assignments also accept the collection displays
of the call profile. An application chain starts with a bare identifier or a
parenthesized scalar expression. Module-function returns, name assignments,
expression statements, and `if` and `elif` tests can use the same application
chain. The adapter reuses the logical-line, parameter, and suite parsers.
It emits a normalized declaration for each `def` and a
normalized `.call` expression for each application. A top-level `pass`
produces no command. [Module adapter](../../Silmaril/Languages/Starlark/Frontend/Module/Defs.lean)

The default profile is unchanged. To admit the stock `set` binding, pass
`(profile := { set := true })` to `Frontend.Module.runUtf8` (or to
`ParsedModule.run` after parsing). The setting follows lexical resolution
into admitted defaults and function bodies. Local and module bindings still shadow
`set`, and a reference to the universal produces the same builtin identity
when called directly or through an alias. See the
[bounded constructor contract](starlark-builtins.md#opt-in-set-constructor).

```starlark
# 雪
def id(x):
  return x
out = id(7)
```

`Frontend.Module.runUtf8` uses the existing `Modules.Resolve.runModule` with
an empty catalog, initial state, and linked table. The example publishes an
integer `out` with value `7`. Calling `id()` reaches a missing-argument error.
Using `id(missing)` rejects the undefined name during validation. The
result distinguishes a spanned frontend diagnostic, a normalized validation
error, and a runtime result with the existing residual state and publication
rules. Parsed commands retain half-open source spans. Backend errors retain
their native payloads because the normalized evaluator has no token-level
provenance. [Module checks](../../Silmaril/Languages/Starlark/Frontend/Module/Checks.lean)

The module body uses the same admitted scalar statement forms as the standalone
function parser. Its expressions, defaults, and call operands use integer
literals, names, `and`, `or`, and conditional expressions. Unary and binary
operators produce an unsupported diagnostic spanning the containing statement,
default, or argument. Module functions admit calls at the root of a return,
assignment RHS, or expression statement.

### Scalar defaults

```starlark
# 雪
seed = 7
def pick(seed=seed):
  return seed
out = pick()
override = pick(seed=9)
```

The default reads the defining module's `seed` when `pick` is installed. The
module publishes `out = 7` and `override = 9`. A separate control puts the
assignment to `seed` after `def` and supplies an explicit named override. It
still fails on the uninitialized default read at definition time.

### Direct calls in defaults

Positional and keyword-only defaults can use a single call to a bare
name, with zero or more scalar positional operands. The parser uses
the shared module application grammar for this form and retains the
existing scalar parser for other defaults. The frontend records the
full default, callee, and operands, with header applications before
body applications in the located command.

Lowering places the call in the existing plain normalized default
expression. Resolution reads the callable in the defining module,
including its file-local load aliases. The checked definition rule
evaluates each default once in declaration order and installs the
closure after all defaults succeed. Omission uses the saved value,
and an explicit actual overrides it. The first default error keeps
the reached state and prevents closure installation and publication.
[Definition evaluation theorem](../../Silmaril/Languages/Starlark/Functions/Lowering/Denotation/Thms.lean)

The three-file fixtures import a callable into a wrapper header and
load the wrapper from a consumer. Lean checks allocation order,
saved list identity on repeated omission, overrides of both formal
classes, and retained allocations when a middle default fails.
Pinned Go compares the same outputs, saved-value identity, and
successful dependency publications. Go-only print probes check the
call order, count, and skipped later default.

Computed callees, nested or conditional call defaults, named actuals,
and spreads in default calls remain outside this slice. The checked
wrapper trace for lexical defaults and the standalone scalar parser
retain their existing scope.
[Default-call checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/DefaultCallChecks.lean)

### Comprehension-bearing defaults

A UTF-8 module definition can use a recursive comprehension expression in
a positional or keyword-only default. The same expression grammar and
placement lowering handle grouping, nested comprehensions and enclosing
operators or calls. The scalar and direct-call header profile still applies
to defaults without comprehensions. File-local imports and existing
collector signatures use the same checked path.

The header resolves its reads in the enclosing module scope, including
when a parameter or comprehension binder has the same name. The body
resolves separately against the function layout. Evaluation proceeds
through the positional and then keyword-only defaults in declaration
order. Only after all defaults succeed does closure installation read the
saved values and bind the function. Omitted arguments reuse those values
and preserve their references across calls. Publication freezes reachable
defaults.

`moduleDefinitionDefaults_agrees` links located lowering and checked
elaboration to the exact operational and denotational command result.
`definition_exec_iff_denoteOrder` makes the per-default sequence and first
failure explicit. A failed revisit of the same resolved definition keeps
the previous closure and the effects of the reached default stages. The
checks also observe retained allocations, frame restoration, and iterator
release. The revisit runs the UTF-8 command against a reached Lean store.
The default Go module policy rejects global redefinition.

Pinned Go and CPython match the successful omission and override results
and the effects of a failing middle default. When an inner comprehension
site is revisited within a default, Lean and CPython report an uninitialized
later binder. Go reuses that binder's old value and reaches the following
default. The loader control checks file-local access and saved identity in
Lean and Go. Nested definition syntax and the standalone scalar function
parser retain their existing scope.
[Core functions][functions-spec] · [Definition scope](starlark-functions.md#comprehensions-in-parameter-defaults) · [Source theorem](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Same-source controls](../../Silmaril/Languages/Starlark/Frontend/Module/ComprehensionChecks.lean)

### Bare-star keyword-only formals

In a module function header, a bare `*` separates ordinary positional
formals from keyword-only formals. The suffix can mix required and
defaulted formals in declaration order, including a required formal
after a defaulted keyword-only formal. The positional prefix can be
empty. Defaults use the existing scalar grammar. The source tree
retains the separator, whole-formal, name, and default spans. Lowering
passes the two ordered groups to the existing normalized signature.

The checked module frontend follows pinned Starlark-Go for a nonempty
required-only suffix. The pinned spec prose additionally requires a
defaulted formal. `Signature.validateCore` checks that stricter rule
after the shared normalized validation. Empty and repeated separators
and duplicate names receive spanned frontend diagnostics. The Go
comparison checks its corresponding syntax or validation stage.
Named `*args` formals use the same boundary with a collector name.

The shared three-file fixture loads an exported wrapper that calls its
own captured import. It checks omission and override of a saved
keyword-only default, a saved positional default, omission of a required
keyword, and rejection of positional supply beyond the positional
prefix. Lean inspects the reached closure, saved-default order, and
published dependencies. The pinned Go oracle checks the same exports,
errors and load order. A second wrapper has only required keyword
formals and an empty saved-default table. Shared cases supply its
keywords out of declaration order, omit one, and supply it
positionally. Both headers have CRLF span fixtures. The standalone
scalar function parser retains its header grammar.
[Keyword-only checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/KeywordOnlyChecks.lean) · [Pinned spec](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#functions)

### Named positional collectors

A module header can declare `*rest` with or without following keyword-only
formals. The frontend records the separate half-open spans of the star, name,
and whole collector formal. Lowering keeps the positional and keyword-only
lists in declaration order and puts the collector in the existing `varargs`
field. The resolver places its slot after the ordinary and keyword-only slots.
The collector has no default. A repeated star, duplicate formal, or missing
separator is diagnosed at the source boundary. The resolved validator still
checks positional default order.

The three-file UTF-8 fixture loads an exported wrapper that forwards to
its captured import. It checks empty and ordered surplus tuples, saved and
overridden scalar defaults, and omission of a required keyword. The alias
fixture passes one list twice. Lean checks that both reached tuple entries
use the original address and that publication freezes the list. The pinned
Go oracle checks tuple contents, identity against the input list, and the
rejection of mutation after freezing. Lean also checks that a binding
failure keeps the dependencies published, skips the later write, and has
no collector tuple in the residual heap. Go compares observable outcomes.

The standalone scalar function header retains its prior grammar.
The source checks exercise the existing loader and
binder on concrete text fixtures.
[Collector checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/PositionalCollectorChecks.lean) · [Checked wrapper scope](starlark-modules.md#composing-checked-imports)

### Terminal keyword collectors

Module function headers admit a terminal `**kw` with an optional trailing
comma. It can follow positional formals, `*args`, or a keyword-only suffix.
A bare `*` still requires an ordinary keyword-only formal. The frontend
retains the half-open spans of the double star, the name, and the whole
formal, and lowers the name to the normalized `kwargs` field. Resolved
slot order is positional, keyword-only, `*args`, then `**kwargs`.
The parser diagnoses absent or duplicate names, collector defaults, and
formals after the collector. The pinned Go comparison distinguishes its
syntax and validation stages for those cases.

The three-file fixture calls an exported wrapper that forwards its bound
parameters and both collectors to its captured import. Cold and preloaded
cases check that named arguments fill their formal slots, including required
and defaulted keyword-only slots, before the leftover keys are collected
in argument order. The returned dictionary preserves references to the
original list and publication freezes both. Empty packs, repeated explicit
keywords, overlap with a positional binding or another surplus keyword,
and missing formals have separate controls. Lean checks caller restoration,
cache hits and retained heap contents, including operand allocations and
the absence of collector allocations after binding failure. The Go oracle
checks observable results, errors, key order, aliasing and host cache reuse.

These fixtures use the general resolved loader and its operational
correspondence. The specialized published-wrapper trace retains its
positional-collector scope. The standalone header parser and the admitted
default expressions retain their existing scope.
[Keyword collector checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/KeywordCollectorChecks.lean) · [Loader correspondence](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Thms.lean)

### Call arguments

Call arguments use the order positional, named, optional `*`, then optional
`**`. Operands use the module expression grammar, including scalar
expressions, applications, subscripts and collection displays. This admits
calls such as `f(*identity(xs), **identity(identity(kw)))` and call-free
expressions such as `f(*(xs if flag else ys), **(False or kw))`.
`*` accepts list and tuple displays. At a spread root, `**` also accepts
a dictionary display with simple unescaped quoted keys and module operands as values.

```starlark
# 雪
def identity(x):
  return x
def f(a,b):
  return b
xs = [1]
kw = {'b': 7}
out = f(*identity(xs), **identity(kw))
```

The module publishes `out = 7`. Each nested application lowers directly to
one existing normalized call expression. The normalized evaluator reads the
callee first, then evaluates each operand once in source order. It expands the
mapping before the iterable and binds the resulting arguments. An error while
evaluating an operand preempts later operands and expansion. A collision
between a named value and an expanded key reaches binding.

Lowered commands retain every application's full span, callee span, and
grouped operand spans, including spread markers. The records are in preorder,
visiting the callee before operands and operands in source order. The parser
reports a spanned diagnostic where the ordering rules are violated.

The frontend preserves repeated explicit names so normalized validation can
reject them. It also passes required-after-default signatures to normalized
validation. Duplicate keys within a dictionary fail during display evaluation,
while a collision between an explicit named argument and a `**` key reaches
the binder and fails there. The Go controls exercise all three stages and
check the corresponding error messages.
[Module checks](../../Silmaril/Languages/Starlark/Frontend/Module/Checks.lean)

`Frontend.Module.initializes_iff_run` applies the existing module agreement
theorem to the normalized commands. `lowerNamedArguments_names` proves that
successful named-operand lowering preserves explicit names in order, including
repetitions. `lowerCall_operands` identifies the normalized call produced by a
successful lowering, preserves the original span groups, and proves that the
positional count, ordered keyword names, and spread presence agree with the
normalized argument shape. `lowerOperand_call` ties nested operand lowering
to that same call path and records the application location. The kernel
checks the normalized collection
assignments, nested call shape, and callee and operand spans for concrete
UTF-8 inputs. Executable Lean checks cover publication, error precedence, a
named/expanded binding collision, and the single allocation from evaluating
`list(xs)` as a spread operand. A general parser or
source-to-normalized adequacy theorem remains open. [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

The checked text-loader route covers a three-module example whose published
wrapper forwards its own `*rest` and `**kw` through a captured import. Lean
checks the exact normalized commands for the literal UTF-8 files against
the independent producer, wrapper and consumer plans. The prepared
manifest and linked declaration table then use the existing checked graph
theorem for cold loads and histories of actual preload requests. This
gives the same source trace, operational result and loader denotation for
the shared-reference success and explicit-key overlap cases.

Additional text-loader controls distinguish operand evaluation from
expansion. An uninitialized `*` read wins over a later uninitialized
`**` read. When only the mapping read fails, that error wins over an
already evaluated noniterable positional value. When both reads succeed
with invalid values, mapping validation wins. The warning-clean Lean
checks inspect the reached allocations, binding cells and restored
caller. Pinned Go uses the same literal files to check the observed
errors, load requests and frozen result identity. The checked graph
claim uses its existing operand grammar. The additional error controls
run through the general normalized loader.
[Live spread loader checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/LiveSpreadChecks.lean) · [Prepared loader correspondence](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Thms.lean)

### Function-body `for` suites

The UTF-8 module grammar accepts `for target in expr:` with an indented
suite. A target can be a name, a grouped name or pattern, a bare comma
tuple, or a parenthesized tuple or bracketed list of targets. Tuple and
list targets may be empty or nested. A comma distinguishes `(x,)` from
`(x)`. Trailing commas are accepted within delimiters and rejected on
bare tuple targets, matching pinned Go. Each target node retains its
span. The iterable uses the existing module operand grammar, including
names, calls, subscripts and collection displays. Lowering emits
`forInTarget` and keeps applications from the iterable before
applications from the suite. Nested loops and branches use the same
layout rules.

The resolver collects the pattern's name leaves in source order
across the whole function. Repeated names and parameters reuse their
slots. A binder can shadow a global in the iterable itself, so that
read can reach an uninitialized local. A zero-iteration loop leaves
the targets' prior values in place. The existing validation rejects
`break` and `continue` outside a loop, including in an unreached branch.

`forIn_agrees` composes successful operand and suite lowering with
the normalized compiler. `resolveTarget_lowerTarget` derives the resolved
pattern and ordered binder occurrences for every admitted target, and
`forIn_localNames` connects them to the enclosing block layout. The
agreement equates native execution with denotation on the exact outcome
and state. The iterable evaluates once. The cursor delivers list and
tuple elements, dictionary keys in insertion order, lazy range values,
or members of a [bounded reached set snapshot](starlark-builtins.md#bounded-set-iteration).
Bound [`set.add`](starlark-builtins.md#bound-setadd),
[`set.discard`](starlark-builtins.md#bound-setdiscard),
[`set.remove`](starlark-builtins.md#bound-setremove),
[`set.clear`](starlark-builtins.md#bound-setclear), and
[`set.pop`](starlark-builtins.md#bound-setpop) methods keep their receiver
address and cannot edit it during guarded iteration. On a typed empty set,
`clear` is a no-op and `pop` reports emptiness, both before any mutation guard.
[`set.union`](starlark-builtins.md#bound-setunion) is nonmutating: it takes zero
or one exact reached set operand and allocates a fresh set, even during a
loop. [`set.intersection`](starlark-builtins.md#bound-setintersection) is also
nonmutating, requires one exact reached set operand, and retains that
operand's representatives in its order. [`set.difference`](starlark-builtins.md#bound-setdifference)
also requires one exact reached set operand, but keeps the receiver's
survivors in receiver order. [`set.symmetric_difference`](starlark-builtins.md#bound-setsymmetric_difference)
keeps receiver-only survivors before operand-only survivors, in their
respective orders. [`set.issuperset`](starlark-builtins.md#bound-setissuperset)
and [`set.issubset`](starlark-builtins.md#bound-setissubset) validate both
snapshots and return a Boolean without allocating. Their checked inclusion
tests are dual, not their Go iterable scans.
`isdisjoint` is absent at the Go pin and remains absent here. These methods
read snapshots after call operands have run, without acquiring an iterator.
[`set.update`](starlark-builtins.md#bound-setupdate) admits zero or one
exact reached set and edits the same receiver cell only after a complete
bounded plan. Zero and empty operands do not check mutation guards;
nonempty self-update fails because Go's operand iterator guards the
receiver even for a duplicate. The checked call preserves the caller's
iterator stack and any earlier operand effects.
Ordinary [`left - right`](starlark-builtins.md#ordinary-set-subtraction-left---right)
uses the same checked difference plan on two reached sets after evaluating
left then right. Ordinary [`left | right`](starlark-builtins.md#ordinary-set-union-left--right)
reuses the checked one-set union plan on two reached sets, leaving integer
and dictionary `|` unchanged. Ordinary [`left & right`](starlark-builtins.md#ordinary-set-intersection-left--right)
uses the checked intersection plan and keeps right-hand representatives in
right-hand order, leaving integer `&` unchanged. Ordinary [`left ^ right`](starlark-builtins.md#ordinary-set-symmetric-difference-left--right)
uses the checked symmetric-difference plan, preserving left-only members
before right-only members and leaving integer XOR unchanged. A separate
[named set `|=`](starlark-builtins.md#named-set-union-assignment-name--right)
route loads the old local before its RHS and rebinds it only after a
successful exact-set union. [Named set `-=`](starlark-builtins.md#named-set-subtraction-name---right)
uses the same load/RHS/store order with the checked difference plan, and
[named set `&=`](starlark-builtins.md#named-set-intersection-name--right)
uses the intersection plan with right-hand order and representatives.
[Named set `^=`](starlark-builtins.md#named-set-symmetric-difference-name--right)
uses the symmetric difference plan with left-only values before right-only
values. [Direct list-indexed set `|=`](starlark-builtins.md#direct-list-indexed-set-union-assignment-listindex--right)
and [direct list-indexed `-=`, `&=`, and `^=`](starlark-builtins.md#direct-list-indexed-set-difference-intersection-and-symmetric-difference)
use the saved list, raw index and old value. A successful set computation
allocates before the ordinary indexed store, which can still fail.
[Direct dictionary-slot set augmentation](starlark-builtins.md#direct-dictionary-slot-set-augmentation)
uses the same capture/compute/store order with the existing key profile.
The store preserves an equal reached row's key and position, or appends
using the saved key if no equal row remains. [Comprehension-staged indexed set augmentation](starlark-builtins.md#comprehension-staged-indexed-set-augmentation)
uses the same four operations after the existing stages complete. A
failure in the RHS skips computation and store, restores the
caller bindings, and keeps earlier heap effects. Other augmented set
operators remain outside this profile.
Set acquisition is also shared by comprehension clauses, but not by
unpacking the set itself, spreads, or iterable builtins. For each item,
each sequence node checks its arity before writing
its children left to right. A failed outer node leaves all target slots
alone for that iteration. A failed nested node keeps writes by its
earlier siblings, skips the rest of the target and the loop suite, and
stops iteration. Successful unpacking passes through existing value
references, and the last write to a repeated name wins.

`continue` advances the loop, `break` exits it, and return and error
propagate. The loop restores the iterator stack left by the iterable on
every exit, including unpacking failures, and retains reached heap effects.
The theorem uses the supplied collected block and successful iterable
and suite evidence. General byte-parser adequacy remains open.

Shared Lean and pinned-Go controls cover carrier order, empty loops,
target shadowing, nested control, early return, repeated names and
reached errors. Lean also checks bindings, retained allocations and an
existing iterator stack directly in the resolved frame. Go-only controls
use an escaped reader to check residual local writes and host list edits
to check that both the loop and unpacking release their guards. Go's
`UNPACK` closes its temporary iterator before child writes. The Lean
binder checks length and collects from the existing core cursors, which
have no callbacks during unpacking. Dictionaries are admitted as unpack
items in the Go-compatible profile.

Indented function suites also admit simple subscript targets and mixed
name/subscript patterns through `forInMixed`. They reuse the
[ordinary assignment plan](#mixed-name-and-subscript-destructuring).
Receiver and index operands use the ordinary checked expression grammar.
The iterable can use recursive comprehension placement. A loop body can
also use a [bounded inline control suite](#inline-control-suites). Module-level
loops, slice targets, and attribute stores remain outside this profile.
The standalone scalar parser keeps its existing scope.
[Loop agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Normalized binder](starlark-functions.md#loop-target-patterns) · [Lean controls](../../Silmaril/Languages/Starlark/Frontend/Module/ForChecks.lean) · [Go guard and write controls](../../scripts/starlark/frontend/loops.go) · [Pinned prose](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#for-statements) · [Pinned Go target grammar](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/parse.go#L282-L301) · [Pinned Go unpack instruction](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L508-L533)

#### Mixed subscript targets

Name leaves belong to the whole enclosing function layout, including
when an iterable references a name bound by the target. Subscript
operands use that same layout and see earlier writes from the current
item. The iterable evaluates once. Each cursor item supplies the value
for the mixed bind, which runs before the body. A failed leaf keeps the
earlier writes and skips the body and later items.

`mixedFor_agrees` connects located lowering and checked resolution to
exact operational and denotational outcomes. The cursor theorem advances
with the reached state on normal flow and `continue`, consumes `break`,
and propagates return or error. The loop restores the iterator stack
left by its iterable on every exit and restores its private slots without
rolling back language writes.

The same-source controls check continue and break, an alias write after
return, an earlier store surviving nested unpack failure, function-local
shadowing, and guarded destinations. CPython permits the write during
active iteration that Lean and Go reject. It also accepts module-level
loops and slice target syntax. Lean rejects those forms at intake, and
default pinned Go rejects them at resolution. Frozen imports use the
Starlark loader profile.
[Exact agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Cursor theorems](../../Silmaril/Languages/Starlark/Functions/Comprehensions/Expression/Thms.lean) · [Pinned assignments][assignment-spec] · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Postfix applications

A postfix chain can appear directly or within logical and conditional
expressions in a name assignment, return, expression statement, branch
test, or call operand in the module profile. The head can be a bare name or a
parenthesized scalar expression, such as `(f if flag else g)`. The parser
consumes each parenthesized argument group before advancing to the next suffix. Each suffix uses the expression
parsed so far as its callee, so `factory(a)(b)(c)` associates to the left.
The parser's budget depends on token count, with no fixed application cap.

```starlark
# 雪
def identity(x):
  return x
def choose(callable):
  return callable
out = choose(choose)(identity)(7)
```

The first application returns `choose`, the second returns `identity`, and
the final one publishes `out = 7`. Each lowers to an ordinary normalized call
node with its own location entry. The final callee span is the entire
`choose(choose)(identity)` prefix. A parenthesized head includes its opening
and closing delimiters.

`lowerApplication_parts` identifies the lowered callee and relates the
application and grouped operand spans to the normalized call shape.
`denoteCall_calleeFirst` unfolds resolved call evaluation into a single
callee evaluation followed by the operands from its returned state.
`denoteCall_calleeError` proves that a callee error preserves the error state
and bypasses operands. These properties apply at each link in a chain.
A successfully evaluated noncallable value reaches the dispatch check
after operand evaluation and expansion.
[Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

The UTF-8 fixtures exercise four applications, a conditional callee with a
skipped branch, and a failure in the second application. Lean checks that the
first two operand allocations survive that failure and the later operands are
skipped. Pinned Go agrees on export and error outcomes, and a Go-only
mutation control records the effects that survive. A kernel check compares
three left-associated normalized applications and their original UTF-8
spans, then checks the following assignment was parsed separately.

Parenthesized scalar expressions, grouped subscripts, and admitted bound
methods can serve as callees. The normalized checker and evaluator handle
callable values, binding, runtime errors, and the existing restriction on
recursive closure invocation.
[Computed call checks](../../Silmaril/Languages/Starlark/Frontend/Module/ComputedCallChecks.lean)

### Bound list append

The ordinary UTF-8 module expression parser recognizes postfix `.append`.
It can follow a display, call, index or group, and the selected value can be
used as a callee, returned, or stored for later.

```starlark
def collect():
  current = [7]
  original = current
  save = current.append
  current = []
  save(9)
  return original
out = collect()
```

The call returns `None` and updates the list identified when the attribute
was selected. Lookup itself evaluates the receiver once and fails on a
non-list receiver before arguments run. The normal checked call route
evaluates and expands arguments, rejects keywords before checking the one
positional argument, then reads and checks the live list. A reached error
retains receiver and operand effects. Publishing a method freezes its
receiver even when the list is reachable only through that method.

`appendSelection_agrees` connects located syntax, lexical resolution,
the independent selection rules and the exact reached outcome.
`invokes_iff_invoke` and `appends_iff_appendAt` connect the ordinary call
dispatcher to the live-cell and mutation rules. The existing module theorem
composes these results with full publication and restoration.
[Frontend theorem](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Call and value limits](starlark-builtins.md#bound-list-append) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/BoundMethodChecks.lean)

The source slice follows the existing recursive expression placements.
The standalone scalar grammar, attribute targets and new default-expression
placements retain their existing limits.
[Dot expressions][spec-dot] · [Pinned list append][spec-append]

### Bound list extend and clear

The same postfix route recognizes `.extend` and `.clear` on lists. Both can
be saved and called after the receiver variable is rebound. `.extend` takes
one positional iterable and `.clear` takes zero arguments. Both mutate the
reached list and return `None`. For example, `xs.extend(xs)` doubles the
original fields once, retaining their child references. `xs.clear()`
empties the same heap cell, so existing aliases see the empty list.

`attributeSelection_agrees` covers the admitted selectors through
recursive lowering and lexical resolution. The shared builtin call agreement
preserves the effects of the receiver and each reached argument, including
when arguments or mutation guards reject. The same-source controls cover
a changed receiver before the snapshot, an iterated source with a distinct
receiver, and bound exports whose receiver becomes frozen at publication.
[Iterable policies and exact rules](starlark-builtins.md#bound-list-extend-and-clear) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/BoundMethodChecks.lean)

### Bound list pop

The ordinary postfix path resolves `.pop` for lists and dictionaries and
checks each receiver's method at call time. A saved list method retains the
original list address across rebinding. It takes zero or one positional
argument and accepts the ordinary admitted spreads. Index validation uses
the reached list after operand effects. Successful removal returns the
original value and edits the live list. Failure retains reached effects,
including changes to the list made during operand evaluation.
[Index policy, proof and reference differences](starlark-builtins.md#bound-list-pop)

### Bound list insert

Ordinary UTF-8 source can save and call `.insert` on a list. A saved method
keeps the original receiver address across rebinding. Both operands and
admitted spreads run through the usual call path. The method converts the
index, checks mutability, and clips against the list length reached after
operand effects. It returns `None` and edits the original cell, retaining
the stored references of both the inserted value and the existing elements.
[Index policy, proof and reference differences](starlark-builtins.md#bound-list-insert)

### Bound list remove and index

Ordinary UTF-8 source can save and call `.remove` and `.index` on lists.
The shared preparation evaluates the callee and all reached operands before
dispatch, including admitted spreads. Saving the method retains the receiver
address across rebinding. Both methods search the reached list from left to
right with checked equality. Remove mutates only after a guard and a match.
Index validates both optional bounds, searches the selected window, and
preserves the reached store.
[Search, bounds and reference differences](starlark-builtins.md#bound-list-remove-and-index)

### Bound string startswith and endswith

Ordinary UTF-8 source can save and call `.startswith` and `.endswith` on
strings, with the established recursive operands and admitted spreads.
A saved method retains the string present at attribute selection.
The methods check optional byte bounds and test each reached string
alternative. Calls preserve the full store reached by argument evaluation,
including when a bound or tuple element raises an error.
[Byte windows, tuple rules, and oracle differences](starlark-builtins.md#bound-string-startswith-and-endswith)

### Bound string search

Ordinary UTF-8 source admits direct and saved `.find`, `.rfind`,
`.index` and `.rindex` calls. The same `.index` selector dispatches to
the string or list implementation based on the receiver. The methods
reuse recursive call preparation and its admitted spreads. They return
absolute byte offsets, preserve reached argument effects on success
and failure, and observe the existing UTF-8 source and checked index bounds.
[Search order, proof scope and oracle differences](starlark-builtins.md#bound-string-find-rfind-index-and-rindex)

Ordinary UTF-8 source also admits direct and saved `.count`. It shares
search's ordered call preparation and signed byte bounds. A nonempty
needle counts nonoverlapping matches. An empty needle counts decoded
runes plus one, treating each malformed byte in the selected window as
one rune. The reached store is preserved at dispatch.
[Count rules and reference differences](starlark-builtins.md#bound-string-count)

### Bound string partition and rpartition

Ordinary UTF-8 source admits direct and saved `.partition` and
`.rpartition`, with the existing ordered operand preparation and spreads.
Each success returns a fresh tuple of three strings, including on a
miss. An admitted match cuts the receiver only at UTF-8 boundaries.
A failed argument or separator check preserves the reached effects.
[Partition rules, allocation, and oracle scope](starlark-builtins.md#bound-string-partition-and-rpartition)

### Bound string removeprefix and removesuffix

Ordinary UTF-8 source admits direct and saved `.removeprefix` and
`.removesuffix` calls with ordered operand preparation and spreads.
A nonempty match at the selected edge removes one affix and returns
an ordinary UTF-8 string. Empty and missing affixes return the receiver.
The result or error preserves the state reached before dispatch.
[Removal rules, representation, and oracle scope](starlark-builtins.md#bound-string-removeprefix-and-removesuffix)

### Bound string replace

Ordinary UTF-8 source admits direct and saved `.replace`, including
the established spread forms. Calls share ordered operand preparation
and accept two positional strings and an optional signed native count.
A nonempty needle uses nonoverlapping byte matches. An empty needle
uses scalar boundaries. The result or error preserves the state
reached during preparation, and new output obeys the byte-size ceiling.
[Replacement rules, proof scope, and oracle differences](starlark-builtins.md#bound-string-replace)

### Bound string split and rsplit

Direct and saved `.split` and `.rsplit` use ordinary checked UTF-8
calls and the admitted spreads. They accept optional positional
separator and count arguments. Explicit separators select byte
boundaries. The whitespace path classifies Unicode scalars and
preserves the reached remainder when a finite limit is spent.
Each success returns a fresh list within the checked slot ceiling.
[Rules, allocation, and reference differences](starlark-builtins.md#bound-string-split-and-rsplit)

### Bound string strip, lstrip and rstrip

Direct and saved `.strip`, `.lstrip`, and `.rstrip` use the ordinary
UTF-8 caller and its ordered operand preparation. Omission and an empty
string select pinned Go whitespace. A nonempty string selects a Unicode
scalar cutset. The method returns the retained UTF-8 string and preserves
the reached store, including when the cutset is rejected.
[Trim rules and reference differences](starlark-builtins.md#bound-string-strip-lstrip-and-rstrip)

### Bound string splitlines

Direct and saved `.splitlines` accept zero or one positional argument
through the ordinary checked UTF-8 caller. The optional argument is
a Boolean. The method follows pinned Go's LF delimiter policy and returns
a fresh list within the checked slot ceiling. The same source controls
import strings with line breaks through the catalog. The current literal
grammar remains limited to unescaped text.
[Line rules, allocation, and reference differences](starlark-builtins.md#bound-string-splitlines)

### Bound string join

Direct and saved `.join` admit one positional checked iterable. The
ordered scan reads each yielded string's bytes and restores the incoming
iterator stack. Raw separators and raw elements participate in the same
concatenation. A result within the byte ceiling is stored as ordinary
UTF-8 text or as a raw string according to the complete output bytes.
[Iterator order, result size, and reference differences](starlark-builtins.md#bound-string-join) · [Exact-byte source controls](../../Silmaril/Languages/Starlark/Frontend/Module/RawStringJoinChecks.lean)

### Stock repr and str

Ordinary UTF-8 source resolves `repr` and `str` as first-class universal
values when their names are unshadowed. Both accept one positional
argument after ordinary call expansion. `repr` uses the same byte quoting
as `!r` for ordinary and raw-string operands, and `str` preserves those
values. For a direct `bytes` operand, [`repr` quotes the payload with `b` syntax](starlark-builtins.md#binary-repr),
whereas [`str` transcodes it](starlark-builtins.md#binary-str).
Both also admit integers, Booleans, `None`, and binary64 floats. Float
text is the same lowercase shortest spelling as `%g`. Bounded, acyclic
list, tuple, dictionary, and set operands render recursively from the reached
heap. Dictionaries and sets retain the order and spelling of stored keys
or members. Source construction of sets is still [opt-in](starlark-builtins.md#opt-in-set-constructor).
Both calls quote nested strings, including keys. Aliases render
at each occurrence; a list or dictionary on its active ancestor path
faults, including through another container kind. Percent
`%s`/`%r` and brace default/`!s`/`!r` use the same aggregate plans, checking
quote-input and output size only after the full field scan succeeds.
[Dispatch, bounds and proof](starlark-builtins.md#stock-repr-and-str) · [Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringRenderChecks.lean)

### Opt-in callable rendering

Seed `Lists.State.callableRender := true` for standalone execution or in the
runtime of a finite-loader session. The option is off by default and applies
across the chosen session, including direct builtin callbacks, without changing
name resolution or the identity of `str`, `repr`, or their operands. Only
these two conversions with one expanded positional argument and no keywords
use the program-aware renderer. The old direct `bytes` and text conversions
and other argument paths are unchanged. `print`, `fail`, percent and brace
formatting still use their previous renderers, even with this option enabled.

Go renders `<function NAME>` for a named declaration or closure and
`<function lambda>` for a lambda. The name comes from the declaration indexed
by the live closure cell; source lambdas carry a distinct syntax marker.
Neither alias spelling nor binder diagnostics supply display metadata.
An unnamed model declaration without the lambda marker remains unsupported.
An unbound builtin renders `<built-in function NAME>`; a bound method renders
`<built-in method NAME of TYPE value>` using the builtin representation's
method kind. Rendering neither invokes nor modifies the callable. Missing or
wrong-kind cells and missing declarations produce typed faults.

For list, tuple, dictionary and set descent, both conversions substitute these
same callable labels into the existing repr planner. Strings inside either
conversion are still quoted. The planner keeps existing order, first faults,
depth, work and output limits; callable source names are further limited to
128 UTF-8 bytes. Go is not subject to these model bounds, displays active
list/dict cycles with `...` rather than rejecting, and also prints callable
labels through paths deliberately not enabled here.

In the separate 90-chunk stock corpus comparison (print enabled, without the
plain-store profile), the only changed rows on either loader route are for
`misc.star.05`: the two-command chunk now completes **2/2**, up from **1/2**,
by rendering the imported `freeze` builtin as `<built-in function freeze>`.
The default-off rows are unchanged. This does not complete `misc.star`.

[Dispatch agreement](../../Silmaril/Languages/Starlark/Functions/Expressions/Thms.lean) ·
[State preservation](../../Silmaril/Languages/Starlark/Functions/Builtins/CallableRender/Thms.lean) ·
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/CallableRenderChecks.lean)

### Opt-in frozen-list indexed-write diagnostic

Seed `Lists.State.frozenListIndexDiagnostic := true` in the standalone
runtime or the loader session. Only the reached frozen guard of a validated
list indexed write then returns `.frozenListIndex address`; the default still
returns `.frozen address`. Plain and augmented writes share this guard. The
opt-in does not admit the host `catch` binding. When that binding is separately
available, its existing handler projects only the new operation-specific fault
to `cannot assign to element of frozen list`. Uncaught execution still returns
a typed error at the same address. The projection does not inspect a restored
frame or recover the operation from the heap address; generic `.frozen` (for
example on a dictionary write) still has no caught-text projection.

Pinned Go evaluates plain-store RHS, receiver, then index; augmented writes
read the receiver and index before evaluating the RHS, and later attempt the
write on the reached cell. The diagnostic does not change those schedules,
the iterator guards, or the value in a refused slot. It does not roll back
operand effects. Go checks a list index's `AsInt32` conversion and bounds
before entering `List.SetIndex`, then checks frozen before active iteration.
Lean keeps its existing checked list-index normalization and types, including
an ordinary range fault for extremely wide integer controls. Tuple assignment
and the Go dictionary's distinct frozen-before-key-hash refusal do not get
new caught messages here. Go catches these other evaluation faults; the
bounded Lean adapter deliberately propagates them unchanged.

[Guard and execution theorems](../../Silmaril/Languages/Starlark/Functions/FrozenListIndex/Thms.lean) ·
[Catch projection](../../Silmaril/Languages/Starlark/Functions/Builtins/Catch/Thms.lean) ·
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/FrozenListIndexChecks.lean)

### Opt-in caught re-entry diagnostic

Seed `Lists.State.recursiveCallDiagnostic := true` for standalone execution
or in the loader session. This option only affects the existing opt-in host
`catch` adapter. The observer uses the declaration ID in the actual
`.recursiveCall` fault to look up the linked declaration's `def` name or
its source-lambda marker. It does not consult the alias, call site, or
heap. It returns `function NAME called recursively` (with `lambda` for a
source lambda); unnamed IR, unknown declaration IDs, non-source spellings,
and names over 128 UTF-8 bytes remain unprojected. With the option off,
all caught and uncaught faults behave as before. With it on, uncaught
faults still have the same declaration ID. Other catch projections do not
change.

The pinned [Go interpreter](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L26-L73)
checks whether the same function **code** is active, not whether the same
closure value is active. Re-entry is rejected after evaluating and expanding
the actuals but before binding them or running the second body. This applies
to direct and mutual recursion and to distinct closures of one declaration;
sequential calls after return are allowed. Rejected paths retain already
reached effects. Go's first function chunk has recursion off; the eighth
explicitly enables it and completes in Go, but a forced-off Go control rejects
`b`. The ordinary Lean loader still does not enable recursion.

[Projection and agreement theorems](../../Silmaril/Languages/Starlark/Functions/Builtins/Catch/RecursiveCall/Thms.lean) ·
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/RecursiveCallCatchChecks.lean)

### Opt-in bounded recursive activation

The caller supplies one Boolean per source entry to `Module.Loader.prepareUsing`
(missing entries default to false). `Prepared.load` ignores this policy;
`Prepared.loadWithRecursion limit` uses it. Select entries by their dialect
options, not by the spelling of calls. The policy follows the linked
**callee** declaration across aliases and imports. Reuse sessions only with
that same prepared graph and policy, including the limit. Standalone IR
callers can use `Functions.RecursiveActivation.run` with linked declaration IDs.

Unmarked code still consumes its own declaration permit and cannot re-enter.
Marked user functions share a limit of 0–64 simultaneously live activations;
the first activation of marked code counts. A child takes one permit from
its parent's list; the parent keeps its own list when resumed. This is not
fuel spent on instructions or on the total number of calls. The actual
closure identity, captures, saved defaults, argument binder, fresh local
cells, and caller restoration are unchanged. Operand and spread faults
precede the limit check; the limit check precedes argument binding. Effects
already reached survive failure. Exhaustion raises a typed
`recursiveActivationLimit` for the linked declaration, not a caught string.

In pinned Go, `TestExecFile` tests each separator-delimited chunk's
`option:recursion` independently. The option follows the callee's compiled
program. Go pushes **every** callable frame (including the top level and
builtins), and an enabled Starlark function rejects entry if that pushed
stack exceeds 100,000 frames, before it binds arguments. Non-callables and
invalid argument expansions fail before the push. Activations have separate
local slots and fresh cells for captured locals, but share existing
closure free variables and default objects. Return and fault both pop the
frame; unwinding does not roll back mutations. The Lean user-activation
bound intentionally does not implement Go's stack accounting or its
`Starlark stack overflow` diagnostic.

With only the declaring stock entry marked, unchanged `function.star.08`
completes 7/7 commands rather than 2/7, exporting `a`, `c`, and `e` with the
real `assert.star` on cold and warmed loads. `recursion.star.01` advances
from 2/5 to 4/5 and stops at the final runaway assertion with the distinct
Lean limit. Go completes both chunks. This is not whole-file coverage or
stack-overflow parity.

[Activation and execution agreement](../../Silmaril/Languages/Starlark/Functions/RecursiveActivation/Thms.lean) ·
[Loader agreement](../../Silmaril/Languages/Starlark/Modules/Loader/Thms.lean) ·
[Source checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/RecursiveActivationChecks.lean)

### Call-frame accounting for a future explicit evaluator

`Functions.CallDepth` is a separate executable accounting protocol, not a
loader option. Its stack counts module initializers, user functions, and
builtins (including a builtin that calls back into Starlark). For a user
entry with the callee's recursion bit set, the attempted push counts:
100,000 is admitted and 100,001 is rejected. Builtins do not run that guard.
Unmarked user entries instead check the active **code** identity. A module
initializer and a function have separate linked identities, and closure
allocation does not change the code identity.

`enter` is the boundary after callable selection and argument expansion.
`beginCall` gates a supplied binding step and leaves a successful callee
active for a continuation. A guard rejection leaves the caller stack and
already reached payload unchanged. A binding fault retires the failed frame
and keeps the payload from binding. `leave` retires the top admitted frame
on return or fault without reevaluating the caller. The typed overflow
carries the attempted depth and has the pinned Go diagnostic bytes. That
projection belongs only to this accounting protocol: the ordinary evaluator
and `assert.star` do not consume it, and no activation or fuel limit is
renamed to overflow.

Separate pinned Go controls reach the actual boundary, check rejection before
binding in a builtin callback, distinguish a binder fault one frame below it,
and successfully call unmarked code above it. Executable Lean observations
match call-depth, attempted-depth, reached visit counts, unwind, and the
overflow bytes for those call shapes. They are checks of the independent
accounting protocol, not executions of those Starlark controls by Lean.

The existing evaluator still descends structurally on a list of declaration
and recursive-activation permits and invokes continuations through Lean calls.
Removing that descent or raising its limit would not supply a stack-safe
Starlark evaluator. A future driver must suspend expression and statement
continuations, including builtin callbacks, thread the frame stack through
loads and unwinds, and connect its overflow to the actual catch path. Until
then, `function.star.08` still completes under the bounded activation profile,
and `recursion.star.01` still stops at that profile's distinct limit after
4/5 commands. No stock execution changes here.

[Accounting and binding-boundary theorems](../../Silmaril/Languages/Starlark/Functions/CallDepth/Thms.lean) ·
[Executable boundary checks](../../Silmaril/Languages/Starlark/Functions/CallDepth/Checks.lean)

### Opt-in explicit linked call assignment

`Module.Continuation.runUtf8` parses, links and validates a single host-free
source with the ordinary frontend. It admits top-level atomic assignments,
function definitions without evaluated defaults, and `name = callee(...)`
with an atomic callee and zero or one atomic positional operand. The reached
user declaration must return an atomic expression, optionally after an atomic
local assignment. These are resolved IR shapes, not source names or test
patterns. There is no fallback for loads, builtins, keywords, spreads, nested
calls, loops, or other unsupported shapes.

After operands and expansion, the driver reads the genuine linked closure
and uses `CallDepth.beginCall` with the module frame already present. It
uses the ordinary binder, argument packing, captured slots, and fresh-local
allocation. On admission it records the caller frame and assignment as a
suspended continuation; it has not entered the body or stored the result.
The leaf executor uses the existing call-free denotation. On return or fault,
`CallDepth.leave` retires the user frame, the caller's bindings are restored,
and the reached heap survives. The result is stored only on return. Binder
faults and body faults use the ordinary module outcome; normal publication
uses the ordinary freeze and restore path. `runUtf8_sound` proves equality
with the ordinary byte frontend for every language outcome of this slice,
including the exact residual state.

The command driver is structurally finite and uses no evaluator fuel. Its
unsupported and accounting outcomes are distinct from language faults.
Only two call frames are reachable in this source slice; overflow and re-entry
are not claimed as reached. This does not replace the bounded recursive
profile, extend the supported stock profile, or implement Go's runaway or
catch behavior. The next driver increment needs a continuation for a call
inside a user body, without calling the ordinary recursive evaluator there.

[Byte-entry agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Continuation/Thms.lean) ·
[Source and suspension checks](../../Silmaril/Languages/Starlark/Frontend/Module/Continuation/Checks.lean)

### Opt-in nested linked call assignments

`Module.Continuation.Nested.runUtf8 budget` keeps the same single-source,
host-free linking and root forms. In addition to the call-free leaf bodies,
a reached user body may be `slot = callee(atom?); return atom`: the callee is
an atom and takes zero or one atomic positional argument. Each linked entry
uses the same `CallDepth.beginCall` and binder as the single-call slice. The
caller, destination and return atom are data on a LIFO stack. The driver
makes a tail transition to the next request without invoking the ordinary
recursive evaluator for the nested call. On success it retires the frame,
restores the caller, writes the destination, and evaluates the return atom.
On a binder or body fault it unwinds with the reached heap, without writing
an uncompleted target or evaluating that caller's return atom.

The explicit budget resets at each root command and counts call requests,
including the root call assignment. Exhaustion is checked before starting
the next request's operands. Unsupported shape, budget exhaustion, unmarked
code re-entry, and language outcomes are distinct. This slice never marks
callees recursive, does not deliver catch-visible Go overflow, and does not
add load or builtin callback support. Every `.done` outcome at any supplied
budget agrees with the ordinary byte frontend, including all residual state;
the agreement theorem does not equate any stop with a language outcome.

[Byte-entry agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Continuation/Nested/Thms.lean) ·
[Source and unwind checks](../../Silmaril/Languages/Starlark/Frontend/Module/Continuation/Nested/Checks.lean)

### Opt-in bound string-search identity

Seed `Lists.State.boundSearchIdentity := true` for standalone execution or
in the loader session. Selecting `count`, `find`, `rfind`, `index`, or
`rindex` on a supported text receiver allocates a fresh immutable identity
in the shared heap. A saved method retains its identity and its actual
receiver. Calling a saved method uses the existing search implementation;
reading a field that stores a method does not bind it again.

Pinned [Go Starlark](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go)
compares bound builtins by identity. Its hash uses only the method name:
for these short names, FNV-1a xor 5521. Lean admits these checked identities
in the bounded `set` constructor and membership. Repeated insertions of an
alias retain the first representative; different bindings survive a hash
collision in insertion order. Other bound methods, dictionary keys, set
mutators and general builtin hashing are not widened by this option.

With the earlier opt-ins also enabled, the first separated `function.star`
chunk reaches 49 of 50 commands. The set constructor produces ten distinct
members. Without the separate cardinality option below, the final stock
assertion stops at `len(set)`.

[Selection and call preparation](../../Silmaril/Languages/Starlark/Functions/BoundSearchIdentity/Thms.lean) ·
[Set constructor agreement](../../Silmaril/Languages/Starlark/Lists/GoSet/Runtime/Thms.lean) ·
[Membership agreement](../../Silmaril/Languages/Starlark/Lists/GoSet/Snapshot/Thms.lean) ·
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/BoundSearchIdentityChecks.lean)

### Opt-in live set cardinality

Seed `Lists.State.setCardinality := true` in the standalone state or loader
session. This is independent of the resolver's `set` admission and of
`boundSearchIdentity`: a module can count an already-admitted live set
without enabling new bound-method identities. The actual `len` builtin, even
when passed as a value, counts the stored distinct representatives at a
checked `.set` address. It does not use iterable collection, hash any member,
or acquire an iterator. Frozen and actively iterated sets can be read.
An absent address or a cell of another kind produces the existing typed
heap-read fault. With the option off, the former `len` type refusal remains.
The option does not change argument validation, set mutations, or key
admission.

With both options and the earlier field/host profiles enabled, the real
final assertion of the first separated `function.star` chunk passes and
the chunk publishes. This is not whole-file completion.

[Cardinality and invocation agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/SetCardinality/Thms.lean) ·
[Source and invalid-reference controls](../../Silmaril/Languages/Starlark/Frontend/Module/SetCardinalityChecks.lean)

### Bound string format

Direct and saved `.format` use the ordinary checked caller, including
supported positional and keyword spreads. Templates may be ordinary text
or raw Starlark strings. Escaped braces, positional and keyword selection,
and default or explicit `!s` substitution preserve UTF-8 and raw bytes.
Checked `!r` quotes Unicode and raw Starlark strings and also admits
integers, Booleans, `None`, and floats. All three admitted conversions
share the scalar float spelling.
Formatting preserves reached argument effects on faults and allocates
no language heap cell. The frontend still requires supported source
literals and method operands.
[Field syntax, render limits, and reference differences](starlark-builtins.md#bound-string-format) · [Same-source controls](../../Silmaril/Languages/Starlark/Frontend/Module/StringFormatChecks.lean)

### Bound string isspace

Direct and saved `.isspace` use the ordinary checked UTF-8 caller and
accept an empty actual argument list. The predicate returns False for
empty input and otherwise checks the Go Unicode White_Space class in
scalar order. The reached argument effects are preserved even when an
unexpected argument or an earlier operand failure prevents dispatch.
[Predicate rules and reference differences](starlark-builtins.md#bound-string-isspace)

### Bound string isalpha, isdigit and isalnum

Direct and saved `.isalpha`, `.isdigit` and `.isalnum` accept an empty
actual argument list. The nonempty scalar scan uses pinned Go Unicode
15.0.0 Letter, Decimal Digit, and their union. Successful dispatch has
no store effect. The checked caller retains reached argument effects on
keyword, arity and earlier operand failures.
[Class definitions, proof and reference differences](starlark-builtins.md#bound-string-isalpha-isdigit-and-isalnum)

### Bound string islower, isupper and istitle

Direct and saved `.islower`, `.isupper` and `.istitle` accept no
arguments. The first two test the pinned fold-cased witness and simple
mapping stability. The title test uses the pinned Go scalar transitions.
The checked caller retains reached argument effects on keyword, arity
and earlier operand failures.
[Case rules, proof and reference differences](starlark-builtins.md#bound-string-islower-isupper-and-istitle)

### Bound string lower, upper, capitalize and title

Direct and saved case conversion methods use the checked UTF-8 caller and return immutable strings within the byte ceiling. Title follows the first-scalar and emitted-scalar policies of pinned Go.
[Conversion rules and mapping controls](starlark-builtins.md#bound-string-lower-upper-capitalize-and-title)

### Bound string elems

Direct and saved `.elems` calls yield an immutable byte-indexed view.
Checked `list(view)`, `tuple(view)` and indexing preserve each one-byte
string, including invalid standalone UTF-8 bytes from a multibyte receiver.
Function loops, comprehensions, unpacking and positional spreading read
the same byte cursor. Each acquisition starts at the first byte.
Checked [`join`](#bound-string-join) can reassemble the fragments. Further byte-aware operators remain open.
[Runtime rules and limits](starlark-builtins.md#bound-string-elems) · [Shared UTF-8 source](../../Silmaril/Languages/Starlark/Frontend/Module/StringElemsCursorChecks.lean)

### Bound dictionary get and clear

Ordinary postfix expressions admit `.get` and `.clear` on dictionary
receivers. Selection captures the reached dictionary address and passes
the bound value through the usual call path. A saved method keeps the
original receiver across rebinding and sees mutations made while
evaluating arguments. Selection of `.clear` dispatches by receiver type,
so list and dictionary aliases each use their own update rule.

`attributeSelection_agrees` covers recursive lowering for both methods.
The checked call rules preserve the exact reached effects of argument
evaluation and dispatch. The loader controls compare publication through
a bound method and subsequent reads or guarded clear. The dictionary
profile follows pinned Go for `get` on a frozen or actively iterated
table, where the pinned spec differs.
[Lookup, guard and profile details](starlark-builtins.md#bound-dictionary-get-and-clear) · [Same-source controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryMethodChecks.lean)

### Bound dictionary snapshots

`.keys`, `.values` and `.items` use the same postfix and callable path as
`.get` and `.clear`. Each invocation reads the dictionary bound at
selection time. It allocates the list from the table as reached, including
any earlier writes. Saving the method before changing the receiver is
distinct from saving the list returned by calling it.

```starlark
table = {7: 8, 2: 3}
read = table.items
table[7] = 31
saved = read()
table.clear()
out = saved[0][1]  # 31
```

The checked rules admit frozen and actively iterated reads, and follow the
receiver when publishing a saved method. The normal argument pipeline
still evaluates any supplied operands before reporting an arity or keyword
error. Attribute stores, discovery and bound-method identity or keys
remain outside the slice.
[Snapshot rules and oracle comparison](starlark-builtins.md#bound-dictionary-snapshots)

### Bound dictionary pop and setdefault

The stock postfix path admits `.pop` and `.setdefault` on dictionaries.
A saved method keeps the original table while a receiver variable is
rebound, and reads the entries after the argument expressions have run.
Both have checked one- and two-argument cases. Pop distinguishes an
omitted default from an explicit `None`. Setdefault uses `None` when the
default is omitted.

The independent guard, lookup and ordered edit rules agree with the
denotation on the full reached state. The loader controls check
publication through method-only exports. The shared selector binds the list
method for a list receiver.
[Method agreement and divergences](starlark-builtins.md#bound-dictionary-pop-and-setdefault)

### Bound dictionary popitem

The ordinary stock attribute path admits `.popitem` on dictionaries, including
saved methods. It uses the same checked source call path and reads the live
receiver after argument effects. A successful call removes the first ordered
row and returns a fresh pair with its original references. Empty, frozen and
active-iteration errors preserve the reached heap. Same-source controls cover
rebinding, spread effects, numeric key replacement, shared children, guards,
and CPython's last-in selection.
[Method agreement and divergences](starlark-builtins.md#bound-dictionary-popitem)

### Bound dictionary update

Ordinary UTF-8 source can call or save `.update` on dictionaries and use
explicit positional and keyword operands or admitted `*` and `**` expansions.
The method applies positional mapping rows or yielded two-field pairs before
keywords, using the receiver's reached canonical table. Source controls
observe the row order, retained operand effects and committed prefixes
after pair, key and duplicate-keyword errors. The method restores the
iterator stack on both exits.
[Method agreement and divergences](starlark-builtins.md#bound-dictionary-update)

### Calls in return expressions

Module functions use the same suite parser as the standalone scalar frontend.
Within those suites, a `return` can take a postfix application at its root,
including a return inside an `if`, `elif`, or `else` branch. The adapter
lowers it to `Modules.Resolve.Statement.ret (some expression)`. Existing
body resolution selects the callee binding and collects captures. The
declaration compiler assigns the ID and emits `Body.returnExpr`, which the
existing denotation evaluates in the function frame.

Shared UTF-8 controls exercise a global callable and a callable parameter
that shadows a global function. A failed inner callee masks a later operand
failure, and an undefined callee is rejected during resolution. The kernel
checks the normalized return tree and the application, callee, and operand
spans retained on the declaration. The standalone `parseFunctionUtf8` entry
point keeps the scalar body profile.
[Return call checks](../../Silmaril/Languages/Starlark/Frontend/Module/ReturnCallChecks.lean)

### Call-valued name assignments

A module function can use `name = f(...)` or a postfix chain as the entire
assignment RHS. This includes assignments in indented branches. The
frontend emits the existing normalized `Statement.assign`. The declaration
compiler collects the target in the function layout and emits
`Body.assignExpr`, which writes the local slot after the RHS succeeds.

The shared branch fixture assigns through a callable parameter that shadows
a global function. The next statement reads the assigned local, and module
publication still sees the original global binding of the same name. Taking
the other branch leaves the local uninitialized. Lean checks the resolved
local read, write, and callee slots, and the kernel checks the assignment
and exact UTF-8 application spans.

In the failing fixture, the first call error preserves an earlier local
value and suppresses the later assignments. Lean checks the residual heap.
A Go-only mutation control observes the effect of the first assignment's
operand and confirms that the next RHS is skipped. The assignment targets
in this profile are bare names.
[Assignment call checks](../../Silmaril/Languages/Starlark/Frontend/Module/AssignmentCallChecks.lean) · [Go effect controls](../../scripts/starlark/frontend/spreads.go)

### Standalone pattern assignments

An indented module function suite can assign to the same grouped,
bare tuple, parenthesized tuple, and list patterns as a `for` target.
The syntax works inside branches and loops. Bare tuple right-hand
sides are admitted here, so `a, b = b, a` evaluates both reads before
writing either name. A trailing comma requires delimiters on either
side of the assignment. The RHS uses the existing module operand
grammar. The direct simple-name assignment path still handles `name = expr`.

Lowering emits `Statement.assignTarget`. `assignTarget_localNames`
collects name leaves across the entire function, including inactive
branches. A leaf can shadow a global in the RHS itself, and repeated
leaves reuse a single slot. `assignTarget_agrees` composes successful
RHS lowering and resolution in the collected block with the native
assignment rule and exact denotation. The RHS runs once before any
target write. An RHS error keeps reached effects and skips the binder.
Each sequence node first checks its arity and then assigns its children
left to right. A nested failure keeps earlier sibling writes and skips
later writes and statements.

Shared Lean and pinned Go fixtures cover swap, repeated targets, nested
suites, dictionary key order, shadowing and first errors. Lean also
checks reached local values, allocation order and the existing iterator
stack before frame restoration. The pinned Go function oracle uses
mutation and an escaped reader to observe once-only effects and local
state after failure. The standalone scalar parser and attribute or
subscript target leaves remain outside this text route.
[Agreement theorem](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Shared fixtures and Lean state checks](../../Silmaril/Languages/Starlark/Frontend/Module/PatternAssignmentChecks.lean) · [Pinned assignments](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#assignments) · [Go assignment target compilation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1247-L1293)

### Caught sequence-assignment diagnostics

The explicitly supplied `catch` host now observes the existing typed unpack
faults. A reached arity mismatch reports the actual and requested counts and
distinguishes too few from too many values. A failed unpack of a scalar, text,
or bytes reports its type. An unsupported iterator (such as a set at this
boundary) or heap fault does not become a Go non-iterability message. The
change does not admit a new iterable, change target binding or catch supply,
or stringify uncaught module errors. Effects before the first fault remain
visible, and the iterator stack is restored at the same catch boundary.

With the real `assert.star` provider, the separated `assign.star.19` chunk
now delivers the caught loop-target arity error, continues with `x.append(4)`,
and publishes `f` and the frozen `[1, 2, 3, 4]` list. The deliberately failing
sequence-assignment chunks still fail. This is not completion of `assign.star`.
[Pinned Go UNPACK](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L508-L533) ·
[Target and catch agreement](../../Silmaril/Languages/Starlark/Functions/Builtins/Catch/SequenceAssignment/Thms.lean) ·
[Source controls](../../Silmaril/Languages/Starlark/Frontend/Module/SequenceAssignmentDiagnosticChecks.lean)

### Module-level pattern assignments

Module commands accept the same name patterns and RHS grammar as
function-suite assignments. The frontend emits the ordinary normalized
`Command.assignTarget`. `assignTarget_globalNames` places each leaf in
the whole module's declaration list in source order. Consequently, a
read can reach an uninitialized pattern global even before the command
that binds it.

The pinned core requires one explicit binding per global and disjoint
file-local load aliases and globals. Validation rejects repeated leaves
and collisions with other declarations or leading load aliases before
execution. Pinned Go's default rejects duplicate globals and the
leading-load collision. The reverse collision can compile in pinned Go.
The UTF-8 frontend's leading-load policy rejects that spelling at
intake, and the normalized validator enforces disjointness in both
orders. Go's opt-in `GlobalReassign` permits rebinding and changes
top-level lookup. This policy remains outside the checked core.
[Pinned name binding](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#name-binding-and-variables) · [Pinned Go top-level binding](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/resolve/resolve.go#L315-L342)

`assignModuleTarget_agrees` resolves the RHS in the collected module
block and relates the reached command to exact denotation. The RHS
evaluates once before binding. A nested unpack failure keeps earlier
writes and stops the remaining commands. `initializes_iff_runUtf8`
connects successful UTF-8 intake to exact validation and initialization
outcomes. On success the module freezes all global values, including
private ones, and publishes the public globals. On failure no module is
published, and caller restoration keeps the reached heap. The binder
also admits Go-style dictionary-key unpacking alongside the sequence
inputs described by the prose.

Shared Lean and pinned-Go loader fixtures use cold and genuine preloaded
requests. They check shared frozen lists on success and reached partial
writes on failure. Lean also checks cache entries, caller restoration,
retained allocations and the absence of consumer publication on failure.
The agreement assumes successful RHS lowering and resolution in the
collected block. Attribute and subscript leaves remain outside this text
route.
[Agreement theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Loader agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Thms.lean) · [Module pattern fixtures](../../Silmaril/Languages/Starlark/Frontend/Module/GlobalPatternChecks.lean)

### Subscript reads

Calls and subscripts share a postfix parser. Each suffix wraps the
expression to its left, so `factory()[i](x)[j]` applies in that order.
The same expression grammar handles returns, assignments, tests, loop
iterables, call arguments and collection display operands. Plain string
literals and signed integer literals are available as receivers or keys
wherever that operand grammar applies.

`index_agrees` composes operand lowering, receiver-first lexical resolution
and exact operational and denotational expression outcomes. The receiver
and index run once in that order. The primitive reads from the heap left
by the index. An earlier failure keeps its reached state and skips any
later index, call argument or display element.

| Receiver | Read |
| --- | --- |
| List, tuple, or range | Integer offset, with a negative offset counted from the end |
| Dictionary | An existing entry by a supported hashable key |
| String | Signed 32-bit integer byte offset, with a negative offset counted from the end. Preserves the selected byte as a string even if it cannot decode by itself. |

Pinned Go uses signed 32-bit sequence offsets via `AsInt32`. The checked
ordinary string path follows that conversion and byte selection. Other
checked sequences keep their existing widths, so Lean can still read an
in-range offset of `2147483648` from a sufficiently long lazy range.
Dictionary lookup follows key semantics without that width restriction.
Same-source controls cover the range difference and the shared byte results
and first-error cases.
Module parameter defaults with subscript expressions and host indexing
protocols remain outside this grammar.
[Exact agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go index dispatch](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L681-L710)

### Slice reads

The module operand grammar accepts `value[start:stop]` and
`value[start:stop:step]`, including omitted endpoints and omitted
stride. Slices can precede or follow other postfix suffixes. Function
returns, tests, assignments, and call arguments use the same grammar.
The parser retains omissions in the syntax, and resolution supplies
`None` for each absent operand. An explicit `None` has the same runtime
meaning. The shared slice primitive defaults the stride to 1, offsets
negative endpoints from the length and clamps the results. With negative
stride an omitted stop permits reading through index 0. An explicit
`-1` addresses the last element and remains exclusive.

`slice_agrees` connects lowering and ordered lexical resolution to the
exact outcome of the native slice rule. The receiver and present start,
stop and stride evaluate once, in that order. An operand failure retains
its state and skips all later operands and validation. After successful
evaluation, the reached receiver and its carrier are checked before the
stride, start and stop. A zero stride takes precedence over endpoint
type errors.

| Receiver | Result |
| --- | --- |
| List | Fresh, mutable outer list with the original element references |
| Tuple | Fresh tuple cell in the Lean heap with the original element references |
| Range | Lazy range descriptor, without enumerating or allocating a heap cell |
| String | Selected bytes in an immutable string, even if the result is not UTF-8 |

Pinned Go accepts the same carriers plus bytes and host `Sliceable`
values. Go can reuse the backing array of an immutable tuple at unit
stride. For explicit bounds and strides, Go uses signed 32-bit
conversion and composes range descriptors with host `int` arithmetic.
Lean uses the signed 32-bit conversion for string slices and retains exact
integers for the existing list, tuple and range profiles. Both sides preserve
byte fragments in string results. Source tests cover the retained width
boundary, raw reslicing, original operand effects and allocations. A slice
itself cannot be used as an assignment target.
[Exact agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Core slice semantics](starlark-functions.md#list-and-tuple-slice-reads) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go slice compilation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1340-L1358) · [Pinned Go validation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1266-L1323)

### Simple indexed stores in function suites

Module function suites admit `receiver[index] = rhs` in both straight-line
and nested suites. The three store operands use the ordinary module
expression grammar.
This permits computed receivers and chains such as `boxes[i][j] = value`.
The RHS also accepts bare tuples. Call arguments retain the established
call grammar.

The frontend lowers to `Statement.setIndex`, which declares no names.
`setIndex_agrees` relates successful lowering and resolution to exact
operational and denotational outcomes. The resolver collects reads in
evaluation order. The runner evaluates the RHS, receiver and index once
each in that order, then uses the shared `writeIndex` primitive in the
reached heap. Each operand error retains its state and preempts later work.
The command retains application locations in source order.

List stores use negative offsets against the reached length and check
index type and bounds before the freeze or iterator guard. Dictionary
stores check the guards before hashing. Replacing a key keeps its
position and inserting a new key appends it. Both stores update the
existing cell seen by its aliases. Lean uses exact integer offsets. The
pinned Go list operation passes through its `AsInt32` conversion.

The same UTF-8 fixtures record a trace through aliasing stores, so both
Lean and pinned Go check once-only effects, operand error order and
reached contents. They also cover frozen imports, active list and
dictionary iterators, and guard release after loop failure. The
agreement assumes successful operand elaboration. Mixed patterns and
attribute or slice targets remain separate.
[Store agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Normalized semantics](starlark-functions.md#simple-subscript-assignment) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go write order](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1247-L1276) · [Pinned Go write checks](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L719-L744)

### Indexed augmentation in function suites

The same function-suite target grammar accepts indexed augmented
assignments and emits `Statement.augmentIndex` with the operator.
`augmentIndex_agrees` connects successful operand elaboration to exact
operational and denotational outcomes for the whole admitted family.
The receiver and raw index evaluate once. The old value is read before
the RHS. The operation uses the saved value and write-back uses the saved
target in the reached heap. A negative list index is normalized at both
accesses, so RHS growth can change the element that receives the result.

| Old value and RHS | Operator family | Result |
| --- | --- | --- |
| Integer and integer | `+=`, `-=`, `*=`, `//=`, `%=` | Exact integer operation |
| Integer or float on each side | `/=` | Binary64 quotient |
| Numeric pair including a float | `+=`, `-=`, `*=`, `//=`, `%=` | Binary64 operation |
| Integer and integer | `&=`, `\|=`, `^=`, `<<=`, `>>=` | Signed bitwise operation or checked shift |
| Two strings or two tuples | `+=` | Checked concatenation |
| String or tuple and an integer, in either order | `*=` | Checked repetition |
| List and a list, tuple, dictionary or range | `+=` | In-place extension in cursor order |
| Dictionary and dictionary | `\|=` | [In-place union](starlark-lists.md#dictionary-union) |

Other pairs reach the established assignment type error, subject to
integer-left division's conversion order. Float coercion, signed zero,
overflow, zero divisors and shift counts follow the
[scalar expression rules](#integer-and-binary64-arithmetic-expressions).
Operator errors skip write-back. A write-back guard can reject a store
after an inner list edit or after allocation of an immutable tuple result.
The reached state retains those effects and the RHS effects.

The same sources check every token and capture saved values, alias
mutation, shadowing, failed lookup, first errors, and iterator release.
Go receipts normalize float outputs and reached numeric list or dictionary
entries to raw binary64 bits, with NaNs compared by classification.
The immutable cases share their count and size policy with ordinary
sequence expressions. Pinned Go uses a wider result-size limit and
converts list indices through `AsInt32`. Lean uses exact list indices.
The staged comprehension path keeps its integer addition rule.
[UTF-8 agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Core operation and write-back](starlark-functions.md#indexed-augmented-subscript-assignment) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go compilation](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1095-L1167)

### Module-level indexed stores

Module initialization accepts the same indexed target grammar, including
`=` and all eleven augmented operators in the checked scalar matrix. The frontend lowers to
`Command.setIndex` or `Command.augmentIndex`. These commands add no
global declarations or file-local load aliases. Simple stores evaluate
the RHS, receiver and index once in that order. Augmentation evaluates
the receiver and index once, reads the old value, then evaluates the RHS,
applies the shared operation and writes through the saved target.

`setModuleIndex_agrees` and `augmentModuleIndex_agrees` connect successful
operand elaboration to exact command outcomes. The existing initialization
and loader theorems carry those outcomes through the remaining commands
and publication. A successful module freezes the reached exported
containers and preserves their alias identity. An error keeps the reached
heap and successful dependency publications, skips later commands and
restores the caller frame without publishing the failing module.
Shared Lean and pinned Go sources exercise cold and genuine preload paths,
frozen imports, mutable copies, and an inner list mutation that survives
rejected write-back.

The core specification treats `n += rhs` as a binding and rejects
global-name augmentation. The UTF-8 frontend rejects this spelling at
intake. Pinned Go accepts indexed mutation by default. For a name that is
already bound, Go rejects augmentation by default and permits rebinding
with `GlobalReassign`. An otherwise unbound `n += rhs` can resolve in
default Go and then fails on the uninitialized global read.
[Agreement and declaration preservation](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned core name binding](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#name-binding-and-variables) · [Pinned Go target resolution](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/resolve/resolve.go#L607-L641)

### Lexical-name augmentation in function suites

A plain or parenthesized identifier accepts the same eleven operators.
It declares a slot in the whole function suite, including when the
statement is in an unreached branch. A parameter of the same name already
provides that slot. The old slot is read before the RHS, so an uninitialized
local shadows any enclosing name and preempts RHS effects.

`augmentName_agrees` relates successful RHS lowering and resolution to
exact operational and denotational outcomes. Write-back updates the same
local slot after the shared operation succeeds. List-valued `+=` extends
the original list and writes the same reference. A frozen or actively
iterated old list blocks extension after RHS evaluation. An active
iterator on an unrelated container permits the lexical slot update.
The shared-source controls check every operator, retained RHS effects,
self-extension, mutation through an alias during the RHS, and release
of a loop guard on failure.

The operand family and pinned-Go carrier differences are the same as for
indexed augmentation. The recursive comprehension path uses the same
operator dispatcher. Module-level name augmentation remains excluded.
[UTF-8 agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Core lexical rule](starlark-functions.md#lexical-name-augmentation) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Call expression statements

Module and module-function suites admit a postfix chain as a whole
expression statement, including on either side of a semicolon. The
frontend lowers it to the existing normalized `.eval` command or body
statement. The checked evaluator keeps the state produced by the call
and discards its result. The call introduces no assignment target.

The kernel checks the normalized discard nodes and exact UTF-8 statement,
application, callee, and operand spans in both positions. Lean verifies
that a function branch containing only call statements adds no locals
and that the published module contains only its source bindings. Two
discarded list copies leave allocations in left-to-right order. A skipped
branch contributes no allocations.

Shared Lean and pinned Go fixtures observe an argument failure before the
following semicolon-separated statement. Lean checks that the first
allocation survives while the later allocation and writes are skipped.
Go-only mutation controls observe ordering and suppression directly.
The standalone scalar parser retains its call-free grammar.
[Call statement checks](../../Silmaril/Languages/Starlark/Frontend/Module/CallStatementChecks.lean) · [Go effect controls](../../scripts/starlark/frontend/spreads.go)

### Calls in short-circuit expressions

The scalar parser and module expression parser share one precedence table.
In the module profile, the postfix hook recognizes a call before considering
infix operators. Calls bind more tightly than `and`, which binds more tightly
than `or`. Both logical operators associate to the left. Parentheses can group
logical operands. This grammar is shared by module and function name
assignments, function returns, expression statements, and call operands.

For example, `f() or g()(2) and h(3) or k(4)` lowers as
`(f() or (g()(2) and h(3))) or k(4)`. The kernel checks this exact
normalized tree and the original UTF-8 expression, application, callee, and
operand spans. `lowerOperand_logical` preserves the normalized logical node
and the source order of the application records. `denoteLogical_order` shows
that the evaluator runs the left operand first, uses its resulting state
for the truth test, and evaluates the right operand only when selected.
An error in the left operand or its truth test retains that error and state.

The UTF-8 fixtures exercise module assignment, function assignment and return,
grouped expressions, and a logical spread operand. Lean checks retained
allocation order, skipped operands, and first-error masking. Go-only
mutation traces confirm order and that later operands are skipped.
Lexical resolution still visits the skipped operand.
[Logical call checks](../../Silmaril/Languages/Starlark/Frontend/Module/LogicalCallChecks.lean) · [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

### Calls in conditional expressions

In the module expression grammar, `yes if test else no` accepts postfix
applications in all three operands. The same precedence loop runs for
module assignments, function assignments and returns, expression
statements, branch tests, and call operands. Conditional expressions bind
more weakly than `and` and `or`, and an unparenthesized conditional in the `else` arm
nests to the right.

The kernel checks that
`f() or g()(2) if p() and q() else h(3) if r() else k(4)` lowers as
`(f() or g()(2)) if (p() and q()) else (h(3) if r() else k(4))`,
with the original UTF-8 spans. `lowerOperand_conditional` preserves the
normalized conditional and records application spans in source order,
visiting the consequent, condition, and alternative. The checked evaluator
runs the condition first. `denoteConditional_order` gives its exact state
handoff to the selected arm and preserves a condition or truth-test error.

The shared UTF-8 fixtures check module and function forms, condition failure,
and errors in either selected arm. Lean checks that the condition's
allocation precedes the chosen arm's allocation, and that a reached error
retains its prefix while skipping the other arm and later writes. Go-only
mutation controls observe the same ordering and suppression.
[Conditional call checks](../../Silmaril/Languages/Starlark/Frontend/Module/ConditionalCallChecks.lean) · [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

### Calls in statement branch tests

Inside a module function, `if` and `elif` parse the shared module expression
grammar up to the suite colon. This includes postfix calls, `and`, `or`,
and conditional expressions. An `elif` lowers to a branch in the preceding
false suite, and a missing alternative lowers to `pass`. The frontend
keeps each heading's test span and records applications in heading and
suite source order. Multiline suites may nest, and [inline and indented
arms](#inline-control-suites) can be mixed. Top-level `if` remains outside
the profile.

`compileBody_plainBranch` shows how the normalized statement resolves
its test in the collected block and compiles both suites into one resolved
branch. `denoteBranchExpr_order` gives the exact state handoff from one
evaluation of the test and its truth check to the selected suite. An
earlier true or failing test skips later `elif` tests. The resolver still
visits these tests during validation. The evaluation equation carries a
test or truth-check error with its exact state.

Lean checks the tree and UTF-8 byte, line, and column spans for both
headings and their applications. The pinned Go parser checks the heading
line and column spans on the same CRLF source. Shared fixtures check
parameter shadowing, success in each suite, nested branches, and failure in
a reached test. Lean checks the allocation order and suppressed writes.
Go-only mutation controls record test and suite order and skipped effects.
[Branch checks](../../Silmaril/Languages/Starlark/Frontend/Module/BranchCallChecks.lean) · [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

### Comparison, membership and negation

The ordinary module operand grammar admits `==`, `!=`, `<`, `<=`, `>`,
`>=`, `in` and `not in` in module expressions and function suites.
All eight operators have one precedence level and are nonassociative.
Both Lean and pinned Go reject an unparenthesized chain such as
`a < b in xs`. Postfix expressions bind more tightly than comparison.
Unary `not` binds less tightly than comparison and more tightly than
`and`, `or` and conditional expressions.

`compare_agrees` relates successful source lowering and lexical resolution
to exact operational and denotational expression outcomes. Each operand
evaluates once, left before right. A failure preserves the reached state
and skips the remaining operands and the test. A reached test uses the
heap left by both operands. Unary `not` compiles to one truth test and
intrinsic Boolean results, so names shadowing `True` or `False` have no
effect on negation.

| Operators | Checked values |
| --- | --- |
| `==`, `!=` | Scalars, strings, and recursive lists, tuples and dictionaries supported by the existing equality profile |
| `<`, `<=`, `>`, `>=` | Numeric pairs, Boolean pairs, string pairs, and same-kind lists and tuples in lexicographic order |
| `in`, `not in` | Lists and tuples through element equality, dictionaries through canonical key lookup, sets through bounded scalar-key lookup, strings through contiguous substring search, and ranges through exact integer offsets |

The concrete numeric text profile supplies integers. The normalized
comparator also handles existing binary64 values. String and range
membership reject wrong needle types after both operands succeed. Shared
sources check UTF-8 substrings, signed strides, exclusive stops, wide needles
and reached operand effects. The byte-fragment fixture reaches a slice error
in Lean and a substring hit in pinned Go. The wide range needle hits in Lean
and misses in pinned Go. The checked dictionary profile reports unhashable
key use as an error. Go discards the mapping lookup error and observes a miss.
For sets, Go propagates lookup errors. The checked set profile admits only
scalar queries and reads the reached ordered snapshot without modifying it.
[Set membership contract and limits](starlark-builtins.md#read-only-set-membership) · [String and range policies](starlark-lists.md#string-and-range-membership) · [Dictionary lookup profiles](starlark-lists.md#dictionary-membership-and-lookup-profiles)

Sequence ordering checks each reached pair for equality before applying
the ordering to the first differing pair. The checked depth budget bounds
nested comparisons, including cycles. Shared sources exercise unequal
lengths, incomparable fields, and mutations visible through a nested list
alias. The normalized binary64 controls cover NaNs through both carriers.
[Sequence ordering rules and limits](starlark-lists.md#list-and-tuple-ordering)

[Agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Value profiles](starlark-lists.md#list-and-tuple-equality-and-membership) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go precedence](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/parse.go#L644-L692)

### Integer and binary64 arithmetic expressions

Ordinary module and function expressions admit the following levels, from
strongest to weakest. Parentheses can group subexpressions at any level.

| Level | Operators | Checked operands |
| --- | --- | --- |
| Unary | `+x`, `-x`, `~x` | An integer or float for signs, an integer for complement |
| Multiplicative | `*`, `/`, `//`, `%` | Numeric operands, or a [sequence and integer](#sequence-concatenation-and-repetition) for `*` |
| Additive | `+`, `-` | Numeric operands, or [two sequences of the same carrier](#sequence-concatenation-and-repetition) for `+` |
| Shift | `<<`, `>>` | An integer and a checked integer count |
| Bitwise AND | `&` | Two integers |
| Bitwise XOR | `^` | Two integers |
| Bitwise OR | `\|` | Two integers or [two dictionaries](starlark-lists.md#dictionary-union) |

Postfix calls, subscripts and slices bind more tightly than unary operators.
Unary operators can nest. Each binary level associates left, and the levels
in the table bind more tightly than comparisons, membership, `not`, `and`,
`or` and conditional expressions. Kernel-checked frontend controls inspect
the normalized trees for these groupings. Literal signs retain their
constant lowering. The standalone scalar parser shares these operator levels.
Module defaults retain their existing grammar for calls and also share the
expanded scalar expressions.
[Frontend controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Go precedence](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/parse.go#L628-L698)

`scalarOp_agrees` connects ordered operand lowering and lexical resolution
to the native operational and denotational results. The shared operator
runs after its operands succeed once, left to right. An operand
error skips the remaining operands and the primitive. A type or zero-divisor
error preserves the heap and caller state reached by the operands. Integer
results are exact, including beyond machine width. Floor division rounds
toward negative infinity and a nonzero remainder has the divisor's sign.
The same sources check signed operands, large integers and competing errors
against pinned Go.
[Elaboration and agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Scalar arithmetic](../../Silmaril/Languages/Starlark/Defs.lean) · [Go integer division and remainder](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/int.go#L305-L347)

Complement and bitwise `&`, `^`, `|` operate on arbitrarily wide two's-complement
integers. The Lean bit lemmas specify the result at every position, including
the sign extension of negative values. A left shift multiplies by the
corresponding power of two. A right shift divides by that power and rounds
down, preserving sign extension. The core spec requires a nonnegative count.
This profile follows pinned Go's additional bounds. Both shifts first require
a signed 32-bit count, then reject negative counts. Left shifts also reject
counts of 512 or more, even for a zero operand. Right shifts accept counts
through `2^31 - 1`. These are count bounds. Integer values and results have
arbitrary width. The checked evaluator records a type error for a noninteger
count. Go gives a count-specific diagnostic when the left operand is an integer.
[Core arithmetic spec](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#arithmetic-operations) · [Go count and resource checks](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1097-L1114) · [Signed bit lemmas](../../Silmaril/Languages/Starlark/IntegerBits/Thms.lean) · [Shift formulas](../../Silmaril/Languages/Starlark/Thms.lean)

A decimal float literal may use a leading or trailing point and an optional
signed `e` or `E` exponent. The lexer constructs an exact rational from its
coefficient and exponent, then rounds once to binary64, nearest with ties to
even. It rejects literals that round to infinity, as pinned Go does. For
nonzero coefficients the checked lexer additionally requires the absolute
decimal exponent, after adjusting for fractional digits, to be at most
4096. For example, pinned Go accepts `1e-5000` as positive zero and the
checked lexer rejects it. Unary minus flips the sign bit, including on zero.

`/` returns a float for every numeric operand pair. The other five arithmetic
operators produce an integer for two integer operands and a float when either
operand is a float. Before floating arithmetic, each integer is converted
independently to nearest-even binary64. Conversion rejects magnitudes at or
above the overflow midpoint, while arithmetic on finite operands can produce
infinity. For integer-left `/`, pinned Go checks that conversion even when
the reached right value has the wrong type. All three division/remainder
operators reject either sign of zero in the divisor after coercion.
`//` floors the rounded binary64 quotient. `%` first uses an exact
truncating dyadic remainder, then adds the divisor with nearest-even rounding
when the remainder is nonzero and the operands are on opposite sides of zero.
An exact zero remainder keeps the dividend sign. The same adjustment on
`-1.0 % +Inf` yields positive infinity in the pinned profile.

The numeric proofs characterize the conversion cutoff, results of finite
addition, subtraction, multiplication and division, the floor of a reached
finite quotient, and the remainder adjustment. The operator agreement
theorem includes NaNs, infinities and the exact reached state for operand,
coercion, type and zero-divisor errors. The pinned Go controls compare all
non-NaN results as raw 64-bit encodings, including signed zeros and
subnormals. They compare NaNs by classification because the checked model
uses a canonical encoding for binary arithmetic and Go's NaN sign and payload
can differ. [String `%`](#string-percent-formatting) has its own operand
dispatch. Set carriers of bitwise tokens remain open. The dictionary pair has a separate dispatch for `|` and `|=`. Indexed
and name augmentation also retain in-place list extension for `+=`.
[Core spec](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#arithmetic-operations) · [Pinned Go operators](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L748-L1025) · [Pinned Go remainder](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L534-L552) · [Numeric proofs](../../Silmaril/Languages/Starlark/Binary64/Arithmetic/Thms.lean) · [Binary64 value profile](starlark-builtins.md#resolved-binary64-values)

### String percent formatting

The existing `%` expression grammar admits bounded interpolation when
the evaluated left operand is a UTF-8 or raw Starlark string. The right
operand supplies a tuple's fields, a single value, or a dictionary for
pinned Go's named forms. Interpolation starts after both operands run,
reads their reached store, and preserves raw bytes where the conversion
copies them. The `%c` field supports Go’s integer code-point and
single-decoding-unit string rules. The integer fields truncate
finite binary64 operands toward zero. The checked float fields follow
pinned Go, including finite `%F`, normalized `%e`/`%E`, and shortest
`%g`/`%G`. Scalar float operands to `%s` and `%r` use the same spelling
as `%g`. A reached flag, width or precision byte is an unknown
conversion, not an option. Ordinary numeric modulo uses its existing
rules. String `%=` is outside this slice.
[Admitted conversions, priority and proof](starlark-builtins.md#string-percent-formatting) · [Same-source controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFormatChecks.lean) · [Scientific controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatScientificChecks.lean) · [General controls](../../Silmaril/Languages/Starlark/Frontend/Module/PercentFloatGeneralChecks.lean)

### Sequence concatenation and repetition

The same operator route admits `+` on two strings, two tuples or two lists.
`*` repeats any of these carriers when the other operand is an integer,
in either order. Booleans and floats reach a type error even for an empty
carrier. An empty sequence bypasses the signed-32-bit count check. For a
nonempty sequence the check precedes the rule that zero and negative
counts yield an empty result.

Both operands run once in source order. A later operand can mutate the
list referenced by an earlier operand, and the operator reads its reached
fields. List and tuple results get one fresh outer cell with the original
fields in order. Repetition copies references, including references to
frozen children. An active iterator or freeze on an operand permits the
read. A list result starts mutable, and a tuple result uses the existing
tuple key cache. Strings contain valid UTF-8 and live directly in values.
Go may reuse private immutable storage for empty values. The Lean heap
records each reached tuple result as a cell.

The checked limit is 65,536 result bytes for strings or immediate slots
for lists and tuples, inclusive, for both operations. It is checked
before constructing the result. The bound counts the outer slots and
the direct string bytes. Tuple key caching uses the existing allocator,
and operand effects have their own allocation rules. Go rejects
repetitions at 2³⁰ bytes or slots and has no matching concatenation
guard. Same-source controls exercise the stricter UTF-8 byte limit and
the common signed count errors without allocating large Go products.

`scalarOp_agrees` covers the result and exact reached state. The sequence
lemmas identify the input fields passed to the allocator, the count
bound and the unchanged state when the size check fails. Separate
controls exercise cold and preloaded frozen operands, mutation visible
through shared children, and an earlier operand failure. String and tuple
augmentation reuse these primitives, with a separate in-place list
`+=` path. Same-source controls cover lexical rebinding, the saved
indexed value, shared tuple children, and frozen and active-iterator
write-back failures. Lean checks the retained tuple cell on rejection.
Direct `bytes + bytes` appends the original octets in order without decoding,
replacing malformed bytes, or converting to either text carrier. Empty and
NUL-containing payloads follow the same rule. The existing inclusive
65,536-byte result limit is checked after both operands succeed and before
append. The result or size fault leaves that reached state unchanged. Pinned
Go's same-type `Bytes` addition has no corresponding size guard; larger
results are outside this common fragment. Lexical `x += y` on two bytes
values uses this same join: it reads the old binding before the RHS and
writes only after a successful join. Existing aliases keep their original
bytes. On a read, RHS, or size fault there is no new store; reached RHS
effects are retained. Staged RHS lowering preserves the reached heap and
restores the caller's frame. Indexed and field bytes augmentation and mixed
arithmetic remain unsupported. Ordinary [bytes repetition](starlark-lists.md#direct-bytes-repetition)
uses its own checked rule for bytes and an exact integer in either order.
[Lexical augmentation](../../Silmaril/Languages/Starlark/Functions/NamedBinaryAugment/Thms.lean) · [Octet judgment](../../Silmaril/Languages/Starlark/Lists/BinaryConcat/Thms.lean) · [Execution and staging](../../Silmaril/Languages/Starlark/Functions/BinaryConcat/Thms.lean)
[Exact expression agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Sequence lemmas](../../Silmaril/Languages/Starlark/Lists/Thms.lean) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean) · [Pinned Go dispatch](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L770-L901) · [Pinned Go size and count policy](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1143-L1194)

### Calls in list displays

List displays are atoms in the module expression grammar. Each element
uses that same grammar, including postfix calls, short-circuit and
conditional expressions, and nested list displays. Brackets delimit
the display. Commas separate the elements, and a final comma is optional.
Empty lists and multiline continuations are supported. For example,
`[f(), [a() if test() else b(),], g([h(),]),]` works in a module
assignment, function expression, or call operand.

`lowerOperand_list` emits the existing normalized list node and preserves
application metadata in element order. `denoteList_cons` describes the
single evaluation of the first element and the handoff of its state to
the remaining elements. `denoteList_order` allocates the display only
after all elements have evaluated successfully. A reached failure keeps
its exact state, including successful inner allocations and effects of
the failing element. It skips later elements and the outer allocation.

Lean checks the normalized tree and exact UTF-8 byte, line, and column
spans for displays, elements, and applications. Pinned Go checks the
display and immediate element positions on the same CRLF input. Shared
controls cover nested lists and calls, function bodies, spreads, invalid
separators, and a reached binding error. Lean inspects the allocation
prefix. Go-only mutation traces check element order and skipped effects.
The standalone scalar parser stays call-free. Header displays are admitted
when they contain a [comprehension](#comprehension-bearing-defaults).
[List display checks](../../Silmaril/Languages/Starlark/Frontend/Module/ListDisplayChecks.lean) · [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

### Calls in tuple displays

The module precedence parser shares the opening parse for groups and
tuples. `(f())` groups the call, `(f(),)` makes a singleton tuple, and
`()` makes an empty tuple. After the first comma, the same delimiter
loop as list displays reads the remaining elements with the module
expression grammar. Nested displays, conditional and logical expressions,
and optional trailing commas after multiple elements are supported.
Unparenthesized tuples remain outside this profile. A grouped call can
be a tuple element. Computed callees such as `(f())()` remain outside
the supported callee forms.

`lowerOperand_tuple` preserves element order and collects each element's
application metadata. `denoteTuple_cons` gives one evaluation of the
first element and the exact state handed to the remainder.
`denoteTuple_order` allocates the tuple after all elements succeed and
preserves the exact reached error state. Lean checks a failure after a
completed inner tuple, with no later element effects or outer allocation.
Go-only mutation controls check the reached prefix and skipped effects.

Lean checks grouping, normalized shape, and exact UTF-8 tuple, element,
callee, application, and operand spans. Pinned Go checks the tuple and
element line and column spans on the same CRLF source. The oracle uses
Go's enclosing parenthesis node for nonempty tuples and advances the
empty tuple's closing-token position to its half-open end.
Standalone scalar parsing and root collection displays in parameter
defaults retain their prior scope.
[Tuple display checks](../../Silmaril/Languages/Starlark/Frontend/Module/TupleDisplayChecks.lean) · [Theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean)

### Dictionary displays with expression keys

Ordinary dictionary displays accept the module operand grammar on both sides
of each colon. For example, `{f(x): g(x), (x, 1): y,}` works in a
function return, a module assignment, or a nested expression. The parser
supports empty displays and trailing commas. A direct dictionary operand
of `**` still requires simple quoted keys. Root collection displays in
parameter defaults retain their separate restrictions.

`dictionaryDisplay_agrees` starts with a located display and successful
ordered lowering and lexical resolution of its pairs. It preserves key
and value application spans in pair order. For admitted resolved atoms,
the independent expression judgment agrees with the denotation on the
value or first error and its entire reached state. The empty dictionary
is allocated first. Each key runs before its value, and hash and duplicate
checks run after both have succeeded and before the next pair starts.
`initializes_iff_runUtf8` supplies the separate module boundary after
successful UTF-8 parsing and lowering.

The same-source Go controls compare publication, duplicate and unhashable
errors, operand-error priority and the exact reached mutation trace. Lean
also checks the private partial table and retained operand allocations.
The pinned spec rejects duplicates. Go updates its private display
dictionary before reporting a duplicate, while Lean keeps the first
accepted row. Python's shared display syntax uses last-value semantics
for duplicate keys.
[Pinned spec][dict-display-spec] · [Core rules](starlark-functions.md#collection-displays-and-subscript-reads) · [Agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Shared controls](../../Silmaril/Languages/Starlark/Frontend/Module/DictionaryDisplayChecks.lean)

### List and dictionary comprehensions

Module and function name assignments and function returns admit list and
dictionary comprehensions through recursive expression lowering. Grouping
is transparent. A comprehension may appear in a comprehension head, iterable
or filter, a list, tuple or dictionary display, a subscript or slice read,
an arithmetic, bitwise, comparison, membership or unary operand, a
conditional expression, `and` or `or`, or a call with positional,
explicit keyword, `*` and `**` operands. Existing ordinary subexpressions keep their
original lowering. Generator targets use the existing name, tuple and
list pattern grammar. Each comprehension starts with a required `for`
and may have further `for` and `if` clauses. Parentheses distinguish a
conditional iterable or filter from a clause boundary.

```starlark
x = [[2, 3], [4]]
pairs = ([(x, [x for x in x if x > 2]) for x in x])

def frequencies(items):
  return {key: count for (key, count) in items if count}

out = frequencies([("a", 1), ("b", 2), ("a", 3)])
```

Function `if` tests and `for` iterables use the same recursive lowering.
They evaluate the operand once before selecting a suite or acquiring a
cursor. The selected suite keeps its local writes and its return, break or
continue signal. The temporary binding used to pass the operand is
restored on both exits.

Each first iterable reads its enclosing block once, including the
surrounding comprehension block at a nested site. The head, guards and
later iterables use a lexical block containing all that site's generator
names. They see writes from earlier clauses and iterations. A read of a
later binder before its first write raises the uninitialized-local error
even when the enclosing block has a name with the same spelling. The
bindings never enter the enclosing block or its exports. The frontend
lowers each clause in order and retains application spans in textual
order, including the head before the clauses.

`modulePlacement_agrees` and `returnPlacement_agrees` start at a
located operand with successful recursive lowering and lexical elaboration.
They tie the selected assignment or return code to the exact
independent operational and denotational outcomes. Function-local name
assignment uses the same checked RHS elaboration and the local destination.
The accumulator is allocated before the first iterable.
`execScoped_iff_denoteOrder` places that iterable before fresh generator
slots at any scope depth and restores the surrounding bindings from the
reached state. Each reached
dictionary emission evaluates the key, then the value, then checks and
inserts. Equivalent keys replace the value in its original position.
On failure, later work is skipped, active cursors are released and the
destination keeps its prior binding. `initializes_iff_runUtf8` covers
publication and the reached state after successful UTF-8 intake.
Lean checks the heap and retained accumulator prefixes. Same-source
pinned Go and CPython controls compare values, ordering and reached
mutations on the overlapping profile. Error classes and phases belong to
each language.

Placed operators still use the ordinary scalar, comparison and truth rules.
An operand failure skips later operands and the operator. Comparison reads
live values after the right operand, including mutations to aliased values.
Call operands stage the callee, positional arguments, explicit keywords,
`*`, and `**` in source order. The pinned-Go profile validates the mapping
before the iterable after all operands succeed. In the same-source
named-before-`*` control, CPython evaluates the starred operand first and
supplies the same values to the callee. The direct ordinary `**` display
grammar still requires simple quoted keys.

Lean initializes fresh comprehension locals on each visit. Go retains
the locals for a comprehension site within the enclosing activation.
The revisit controls read a later binder before writing it on the second
visit, including a nested site revisited by an outer generator. Lean
reports an uninitialized local. Pinned Go uses the earlier value and
completes. The core spec places all generator binders in the same lexical
block except for the first iterable.

[Pinned spec][comp-spec] · [Pinned Go resolution][go-comp-resolve] · [Checked rules](starlark-functions.md#list-comprehension-assignment) · [Source proof](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/ComprehensionChecks.lean)

### Expression statements and stores containing comprehensions

The same recursive lowering works in module and function expression
statements, in the RHS of tuple or list assignment patterns,
in all three operands of simple and augmented indexed assignments, and
in the RHS of function-local augmentation. Ordinary operands keep their
existing lowering when the statement needs no placement.

An expression statement evaluates once, discards its value, and retains
the reached heap on either exit. Destructuring evaluates the RHS before
unpacking. A late nested mismatch keeps earlier name writes. A simple
indexed store evaluates the RHS, receiver and subscript once in that order.
An operand error skips later work. The final store reads the saved values
in the reached heap, and its failure retains all effects already produced.
`exec_setIndex_iff_denoteOrder` states the exact operational and
denotational outcome of those phases.

The pinned Go and CPython controls compare the visible mutation trace and
first error, including a partial nested unpack and failing write-back.
Lean and Go reject list assignment during active iteration. CPython
performs the same assignment and the alias sees the change. Lean also
checks the retained private heap and restores the caller's iterator
context. The fresh-local comprehension policy still applies.
[Pinned assignments][assignment-spec] · [Pinned mutation rules][mutation-spec] · [Runtime theorems](../../Silmaril/Languages/Starlark/Functions/Comprehensions/Expression/Thms.lean) · [Expression and pattern controls](../../Silmaril/Languages/Starlark/Frontend/Module/ComprehensionChecks.lean) · [Indexed controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Mixed name and subscript destructuring

Ordinary assignment in a module or function suite accepts nested list,
tuple and bare comma targets with name and subscript leaves. Receiver
and index expressions use the ordinary checked operand profile. The
RHS uses recursive placement, including comprehensions. Name leaves
declare bindings in the containing scope. Subscript leaves only read
their operands and write through the resulting receiver.

The RHS runs once before the pattern. Each visited sequence checks its
arity and saves its immediate values before any child runs. This preserves
the later child value if an earlier store changes the list just unpacked.
A later nested sequence that has yet to be unpacked observes the live
heap. Subscript leaves evaluate receiver and index in order when reached
and see previous name bindings and stores. A failed RHS skips all
leaves. A later operand, unpack or write failure preserves earlier
writes and their effects.

`mixedAssignment_agrees` connects located lowering and checked
elaboration to the exact independent module and function outcomes.
`exec_assignPattern_iff_denoteOrder` exposes the RHS boundary, and
`AssignmentPattern.sequence_denote` and `children_denote` describe
unpacking and sibling order. The ordinary indexed store rule supplies
the write guards.

Pinned Go and CPython check the same ordinary and comprehension RHSs,
including aliasing and the first reached failure. Lean and Go reject a
store to a list under active iteration and keep the earlier child update.
CPython completes that assignment. The frozen-import control uses the
Starlark loader and retains an earlier store before rejection.

[Pinned assignments][assignment-spec] · [Go leaf and sequence compilation][go-assignment-leaves] · [Source theorem](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Runtime rules](starlark-functions.md#mixed-name-and-subscript-targets) · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Immutable bytes as a plain subscript target

In a plain `receiver[index] = rhs` store, the RHS runs first, the receiver
second, and the index expression third. Any operand fault stops this schedule
before the write. Once all three values have been delivered, a `bytes` receiver
refuses assignment before inspecting the index value. Empty bytes, out-of-bounds
or non-integer indices, and all RHS values therefore give the same typed
`.bytesAssignmentTarget` fault and leave the reached state intact. In
[the pinned Go evaluator](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L719-L742),
`Bytes` implements neither `HasSetKey` nor `HasSetIndex`, so the indexed-store
branch never converts its index. The existing explicit `catch` host projects
only the new typed fault here. Reads, mutation of other receivers, and
augmented stores keep their previous rules.

[Exact direct and staged outcomes](../../Silmaril/Languages/Starlark/Functions/BytesAssignment/Thms.lean)

### List-display named defaults

`parseFileUtf8WithListDefaults` and `Module.Loader.prepareConfiguredWithListDefaults`
opt into a whole list display in a named definition's default position, such
as `def f(x=[0]): return x`. Intake first keeps the result of the existing
quoted-default profile. Only a collection refusal can trigger the additional
parse on the same tokens, and the new case requires an opening `[` and a
list display ending at `,` or `)`. This does not opt into unrelated default
expressions such as a bare dict or a display followed by indexing. Previously
accepted commands and their exact locations are preserved. It provisions
neither host names nor dialect options.

The parameter lowers through the ordinary list operand or the existing staged
display path if an element needs it. At definition time, the enclosing scope
supplies the free names, elements run once in order, and the closure saves
the list reference. Omitted arguments reuse that reference; an explicit
argument does not replace it. A reached element error skips the rest of the
display, later defaults, and closure installation while retaining earlier
effects. [Direct and staged contracts](../../Silmaril/Languages/Starlark/Frontend/Module/ListDefaults/Thms.lean)

The pinned Go evaluator harness runs `function.star` as separate chunks.
In unchanged chunk 2, both Lean loader routes retire all seven commands,
including `f().append(1)`, `freeze(f)`, and the final `assert.fails` at line
131. The published `f` still returns its frozen saved list `[0, 1]`.
This completes that chunk, not the whole file.

A bound list `append` evaluates the receiver and selects the method before
its arguments. It evaluates and expands the arguments before dispatch,
rejects keywords before arity, and performs the frozen/active check only
for a valid single positional argument. The bound method retains the
operation name on the existing frozen refusal; it does not modify the list
or undo reached effects. Only explicit `catch` projects that fault as
`append: cannot append to frozen list`. Uncaught calls remain errors;
other frozen mutations, active iteration, invalid call shapes and missing
methods do not gain a projection. See the
[reached-state and staging contracts](../../Silmaril/Languages/Starlark/Functions/FrozenListAppend/Thms.lean).

### Bare tuple values in assignments and returns

`parseFileUtf8WithBareTupleValues`, `Module.parseUtf8WithBareTupleValues`,
and `Module.Loader.prepareConfiguredWithBareTupleValues` opt into bare comma
lists at two value sites: the right side of simple name assignments and
function returns. They retry only a tuple refusal, on the same spanned
tokens, and retain every previously accepted list-default-profile parse.
For example, `tf = lambda: True, lambda: False` assigns a tuple of two
functions, and `return args, kwargs` returns a tuple of the two values.

This uses the existing tuple operand, not inserted parentheses. Item and
application spans stay in order, operands run once from left to right, and
the tuple is allocated only after all items succeed. A failed item leaves
earlier effects and skips the assignment or return. An item requiring
placement (such as a comprehension or lambda) uses the existing checked
direct and scratch-lowered routes. Call arguments, lambda bodies, parameter
defaults, dict keys, and bare expression statements keep their previous
grammar. A final comma is still rejected in these bare value forms.
[Denotational and staging contracts](../../Silmaril/Languages/Starlark/Frontend/Module/BareTupleValues/Thms.lean)

The pinned `function.star` evaluator chunk 3 completes unchanged in both
loader routes (ten commands, zero reports). Bare tuple values also admit
chunk 5's `return args, kwargs`. With the reached named-function duplicate
observation, both unchanged `assert.fails` commands in chunk 5 (lines 201
and 207) pass, and the chunk completes all seven commands in both routes.
This is chunk completion, not whole-file completion.

### Subscript stores in comprehension generators

A list or dictionary comprehension may place a simple subscript or a
nested name/subscript pattern in its first or later generator. Receiver
and index operands use the ordinary checked expression grammar. The
lexical block collects names only from name leaves. The first iterable
uses the enclosing scope. Target operands, later clauses and the head
read the comprehension block, so a target operand that references a
later local binder can fail on an uninitialized read.

The cursor delivers each item to the same mixed assignment plan used
by ordinary assignments. A reached sequence snapshots its immediate
children, then the leaves run left to right before any subsequent
clause or head. Later leaves observe earlier writes. A binding error
keeps the reached heap, skips the remaining work and unwinds current
and enclosing cursor guards. Comprehension completion restores the
surrounding frame on either exit.

The shared controls check the first iterable's scope, nested patterns,
dict head order, partial writes and cursor release. CPython accepts both
simple and mixed subscript generators. It permits a list write under
active iteration that Lean and pinned Go reject. The frozen-import probe
uses the Starlark loader. All three reject an unparenthesized tuple in a
generator iterable. CPython accepts slice targets. Pinned Go parses
them and rejects them in resolution, and Lean rejects them at intake.

The recursive comprehension frontend uses a separate lexical scope for
its binders. [Ordinary `for` statements](#mixed-subscript-targets) share
the store plan and use the surrounding function's lexical layout.
Receiver and index expressions containing comprehensions remain outside
both target profiles. Attribute stores have their own receiver contract.
[Pinned comprehensions][comp-spec] · [Pinned assignments][assignment-spec] · [Pinned Go resolution][go-comp-resolve] · [Go generator compilation][go-comp-loop] · [Go field receiver contract][go-field-store] · [Execution theorems](../../Silmaril/Languages/Starlark/Functions/Comprehensions/Expression/Thms.lean) · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Augmented stores containing comprehensions

Indexed augmentation evaluates receiver and raw subscript once, then
reads the old value before the RHS. Name augmentation reads the
function-local binding before the RHS, including when it is uninitialized.
The checked operation consumes the saved operands. The final indexed
write uses the original receiver and raw subscript in the reached heap.
For example, a negative subscript is interpreted against the current
list length at write-back, even if the RHS changed that length.

Placed augmentation uses the ordinary carrier and size checks, including
string and tuple `+=` and `*=`, in-place list `+=` and dictionary `|=`.
The exact theorems cover the first error, frame restoration and the reached
heap. A write-back failure can retain RHS mutation, a fresh tuple whose fields
share the original child references, or an in-place extension of the saved list.

The same UTF-8 inputs check successful operations, old-value read failure
before the RHS, an effectful RHS failure, count bounds, and frozen or actively
iterated targets. Lean and pinned Go reject the indexed list writes during
active iteration. CPython permits both writes. The core arithmetic spec treats
negative repetition counts like zero, as CPython does for the tested count.
Lean and pinned Go check the signed 32-bit count before testing its sign on
nonempty tuples. The frozen-import check uses the Starlark module loader, and the
fresh-local comprehension distinction still applies. External comparisons
observe source behavior. Exact heap agreement is between Lean's independent
operational rules and its denotation.

Module names retain the existing rebinding policy.
[Pinned augmentation][augmented-spec] · [Pinned mutation rules][mutation-spec] · [Pinned repetition][repetition-spec] · [Go tuple repetition][go-tuple-repeat] · [Exact outcomes](../../Silmaril/Languages/Starlark/Functions/Comprehensions/Expression/Thms.lean) · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/SubscriptAssignmentChecks.lean)

### Leading loads and UTF-8 graphs

The module frontend accepts `load("label", "export")` and renamed imports
such as `load("label", local_name="export")`. A load requires at least one
import, preserves operand order, and permits a trailing comma. Labels and
export spellings use simple unescaped single- or double-quoted strings.
Export and alias names use the frontend's ASCII identifier profile. Parsed
syntax retains half-open spans for each load, its label, and the exported and
local names. The normalized command retains the whole load span. The existing
validator rejects private exports and conflicting bindings.

The existing public lexer (`lex`, `lexUtf8`) reserves `assert`; the same
scanner serves the module, function, and file parsers. The public
`isAsciiIdentifier` predicate also excludes reserved words, and quoted
export names are checked by that predicate (`invalidImportName`), not
by treating their contents as bare tokens. A renamed import therefore
cannot bypass the restriction on exported `"assert"` or on a bare local
`assert`. The default differential records `assert = 2` as Go-only.
At Go pin `4f4267fb140d1e8b91c9bce55cee2f809e8840dd`, the keyword table
deliberately omits `assert`; the parser and resolver accept it as a name,
parameter, or load binding. This is not an assertion builtin. Go without a
loader still stops at the line 3 `load` of unchanged `bytes.star`. Lean
first rejects bare `assert` at the file's `10:1`, or rejects the quoted
export at `3:21` on the unchanged prefix through line 9. Go's stock test
suite supplies its own assertion library and host operations, which the
frontend does not provide.

`Frontend.Module.Loader.prepare` accepts an array of UTF-8 texts and a caller-
supplied label-to-module-ID table for each text. Array positions are module
IDs. The adapter parses and resolves every supplied text in array order,
appending declarations to one table and retaining the spanned commands.
Frontend and validation errors identify the entry. Label lookup, export
lookup, any reached runtime error, and initialization of dependencies are
handled by the finite loader when a prepared module is requested. The adapter
treats label spellings as opaque strings. Filesystem access and path resolution
belong to the caller. The single-module `Frontend.Module.runUtf8` uses an empty
catalog. Use `Frontend.Module.Loader.loadUtf8` to prepare a graph and start a
cold load, or `Prepared.load` to reuse the matching loader session.
[UTF-8 loader](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Defs.lean)

The same return lowering supports a nullary importer wrapper such as
`def relay():` with the indented body `return imported(11)`, after a leading
renamed load of `id`. The UTF-8 manifest fixture checks that the producer
retains declaration ID 0 and that the consumer wrapper receives ID 1 with
the resolved file-local import capture. Lean and pinned Go both observe the
wrapper's return value. When the wrapper calls `imported()`, the missing
argument preempts a later module assignment. As in the normalized examples,
load and return evaluation use the existing resolved loader. The text
fixture exercises the normalized wrapper shape from #4613.
[Importer controls](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Checks.lean) · [Checked wrapper profile](https://github.com/hiloopai/silmaril-lean/pull/4613)


For module 0, the producer text is

```starlark
# 雪
def id(x):
  return x
```

For module 1, the consumer supplies the label table `[("pkg:dep", 0)]` and
uses this text

```starlark
load("pkg:dep", imported="id")
out = imported(7)
```

The kernel-checked cold load publishes only `out = 7` from the consumer. A
missing export in the leading load leaves only the successful producer in the
cache and the consumer's first body assignment unexecuted. The Go controls
exercise both cases. They also run a late load with a missing export and
observe the preceding assignment. The frontend rejects late loads as outside
this leading-load profile. Nested loads, empty import lists, and private export
names have separate diagnostics or validation errors.
[Loader checks](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Checks.lean)

`Frontend.Module.Loader.runs_iff_load` reuses the existing agreement theorem
after preparation, on the normalized manifest and shared declaration table.
The two-module examples exercise specific source texts. General text adequacy
and a correspondence between Go's partial globals and the Lean session remain
open. [Loader theorem](../../Silmaril/Languages/Starlark/Frontend/Module/Loader/Thms.lean)

## Logical lines and layout

- LF, CRLF, and bare CR each end one physical line. Blank and comment-only
  lines contribute no newline or layout tokens. A physical break inside a
  matched `()`, `[]`, or `{}` pair is ignored for layout. A backslash
  immediately before a physical break also joins lines. Leading whitespace on
  the continuation line is ordinary whitespace.
- A significant line with more leading spaces opens an `indent` level. A
  smaller width must match an open level or zero, and emits one `outdent` per
  level closed. `indent` spans the leading spaces. Each `outdent` is zero-width
  at the first token of the new line. A mismatched dedent highlights its
  leading whitespace. Tabs are allowed between tokens and on ignored or
  continued lines. A tab in significant indentation is a `tabIndent` error
  under the pinned [space-only rule][layout-spec].
- EOF closes any remaining levels. When a final indented statement has no
  physical newline, the lexer inserts a zero-width newline before the
  zero-width outdents and EOF. The tests check that every successful token
  stream in the fixture corpus keeps a nonnegative layout depth and ends at
  depth zero with EOF as its final token.
- A stray or mismatched closing delimiter highlights the closer. An unclosed
  delimiter highlights the innermost unmatched opener. A missing suite and an
  unexpected indent are separate parser diagnostics. Function and statement
  spans end at their final code token. Nested source positions remain available
  in the token stream.

## Admitted surface

| Layer | Covered |
| --- | --- |
| Module statements | Name assignment, including a parenthesized name target, `pass`, and scalar expression statements. Newlines and semicolons separate simple statements. A final semicolon is allowed. |
| Function statements | The same simple statements, bare and valued `return`, and nested multiline `if`, `elif`, and `else` suites. Missing `else` lowers to `pass`. The module entry rejects top-level `if` and `return`. |
| Operands | ASCII names, parenthesized scalar expressions, and arbitrary-precision decimal, `0o`/`0O` octal, and `0x`/`0X` hexadecimal integers, plus checked decimal binary64 literals. Lexical resolution handles the names `None`, `True`, and `False`. |
| Precedence | Strongest first are unary `+`/`-`/`~`, `*`, `/`, `//`, `%`, `+`/`-`, `<<`/`>>`, `&`, `^`, `\|`, comparisons, unary `not`, `and`, `or`, and `a if test else b`. Arithmetic, bitwise and logical binaries associate left, comparisons are non-associative, and conditionals associate right in the `else` branch. |

`unsupported feature` identifies a boundary such as an inline suite, parameter
with a default, nested definition, or a call suffix. Later syntax in that
construct can still be malformed. Parameter binding, function installation, and
module publication remain outside the standalone function entry point. The
existing [Lean quotation](starlark-functions.md#quoting-an-expression-in-lean)
targets the normalized function language and uses Lean syntax.

Load operands retain the existing simple unescaped quoted spelling.
Non-ASCII characters outside comments and quoted literals are possible name
characters pending Unicode category checks. `exhausted` is an internal
recursion guard bounded from input length and token count.

## Ordinary quoted string literals

The module expression frontend admits ordinary strings with one or three
matching single or double quote characters, and their lowercase `r` raw
forms. It finds the closing delimiter first: an unterminated literal, or a
bare physical newline in a single-delimited literal, faults before body
decoding. A triple closes at the first three consecutive unescaped copies
of the opening quote, leaving any further quotes to the lexer. One or two
matching quotes inside its body are text. Backslash consumes the next
physical source unit during delimiter search, even in raw mode. CR, LF, and
CRLF normalize to one LF inside a triple or after a backslash; only cooked
mode drops a backslash followed by LF. Raw mode keeps the backslash and
other normalized body characters without validating escapes.

Cooked strings admit the pinned simple escapes, one to three greedy octal
digits, exactly two ASCII hex digits after `x`, and four/eight after `u`/`U`.
Octal and hex escapes in ordinary strings are limited to `0..127`; Unicode
escapes reject surrogate and out-of-range values. A fixed-width escape
checks remaining **bytes** for truncation before digit validity. The first
bad escape reports the half-open original token span (Go reports its start).
A decoded or literal NUL is data, not EOF. Successful output is ordinary
text: indexed or sliced split bytes still use the existing raw-string
carrier. Non-plain load operands remain outside this profile. The triple
scanner uses the existing source-derived lexer budget, not a fixed limit on
lines or decoded bytes.

[`OctalRuns`, `Escapes`, and `Decodes`](../../Silmaril/Languages/Starlark/Frontend/Lexer/Quoted/Thms.lean)
characterize maximal consumption, exact decoded text, or the first reached
body fault. [`lowersDecodedString` and `rejectsDecodedString`](../../Silmaril/Languages/Starlark/Frontend/Module/Quoted/Thms.lean)
connect that result and source span to the existing string operand lowerer.
[`TripleScans`](../../Silmaril/Languages/Starlark/Frontend/Lexer/Quoted/Triple/Thms.lean)
selects the close or reached untermination over the original source cursor.
`lowersTripleString`, `tripleString_scanFault`, and `tripleString_decodeFault`
compose that scan with decoding and lowering, retaining original byte,
line, and column positions.

The pinned checks include the full `string.star:162–169` hash block,
three unchanged `paths.star` functions with docstrings, the multiline
`.splitlines()` operand of `set` in `float.star:476–501`, and two expected
text operands in `json.star:176–192`. These fragments do not enable `print`
for the whole paths module, optional sets, or the host JSON/assert harness.

## Distinct bytes literals

The module expression frontend admits lowercase `b` and `rb` before single
or triple delimiters. `br` and uppercase prefixes are not recognized as
literal prefixes. It shares ordinary text's delimiter search and physical
newline normalization. Raw bodies keep backslashes and encode the normalized
body as UTF-8 bytes. Cooked numeric octal escapes write one byte through `377`
and reject `400` or above; fixed-width `\xHH` writes one byte through `ff`.
Unicode escapes write the scalar's UTF-8 encoding and still reject surrogates
and out-of-range values. Escape truncation is measured in input bytes, not
Unicode scalars. Neither cooked nor raw binary payloads are converted into
ordinary strings or checked for UTF-8 after decoding.

Success spans include the prefix and both delimiters. Missing closes are
reported from the prefix and win over malformed escapes; errors in a closed
body start at the opening quote (after the prefix) and end at the original
closing delimiter's end. `load` still requires plain string tokens.

[`DecodesBytes`](../../Silmaril/Languages/Starlark/Frontend/Lexer/Quoted/Bytes/Thms.lean)
relates a normalized body to the exact payload or first reached fault.
[`lowersDecodedBytes`, `rejectsDecodedBytes`, and `resolvedBytes_exact`](../../Silmaril/Languages/Starlark/Frontend/Module/Bytes/Thms.lean)
connect those results to the token span, module operand, and state-preserving
binary atom. The carrier supports [direct equality, `type`, and byte-count `len`](starlark-builtins.md#distinct-bytes-observations),
[read-only subscripts and slices](starlark-functions.md#binary-subscript-reads),
and the identity path of [bounded-profile construction](starlark-builtins.md#bytes-construction). The literal differential at the pinned Go revision
uses unchanged binary operands from `bytes.star:27–29` in equality wrappers
and unchanged `len` expressions at `bytes.star:38–41`. The full corpus file
still needs the `assert` loader/provisioning and further binary operations.

## Indented nested function definitions

The UTF-8 **module** entry point accepts `def` inside a function, including
in a branch or a loop. It uses the same header grammar as a module-level
`def`, including defaults, keyword-only parameters and collectors. The
nested suite lowers to one lexical `Statement.define`, not a top-level
command. Source spans retain header applications before suite applications.

Defaults run at each reached definition site in the enclosing frame. Only
successful default evaluation installs a function with the selected live
capture addresses. The body runs on call, not on definition. An escaped
child reads subsequent writes through those same addresses; an
uninitialized capture fails when read. A default error retains prior heap
effects but creates no child closure. In a loop, each reached `def` creates
a new closure and saves fresh defaults, while captures of the loop variable
refer to the same live cell.

`normalizesNestedDefinition_iff` separates header and suite normalization
errors from successful emission. `initializes_iff_runUtf8_of_commands`
then connects the normalized source to the independent module judgment
for the full result, including publication or the exact restored error
state. The standalone scalar parser is unchanged. The module parser also
accepts the [bounded inline definition suite](#inline-definition-suites) below;
a child can also return an [ordinary lambda expression](#lambda-expressions).
No Go option or new stock builtin is enabled.
[Frontend theorems](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) ·
[Lexical definition and capture rules](starlark-modules.md#nested-function-captures) ·
[Same-source fixtures](../../Silmaril/Languages/Starlark/Frontend/Module/NestedDefinitionChecks.lean)

To compare the UTF-8 fixtures, run the oracle from a clean checkout of
`go.starlark.net` at `4f4267fb140d1e8b91c9bce55cee2f809e8840dd`:

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/NestedDefinitionFixtures.lean /tmp/starlark-nested-def
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/nested-def-oracle.go" /tmp/starlark-nested-def)
```

## Inline definition suites

In UTF-8 modules, both module-level and lexical `def` can use a nonempty
sequence of already supported function small statements after the colon,
separated by semicolons, with at most one trailing semicolon. For example:
`def f(): events.append(1); return 4`. The parser uses token-derived fuel
and inspects the suffix only after parsing a complete small statement. A
semicolon inside a string is literal data, and continued expressions retain
their existing delimiter rules. Each statement's span excludes separators;
the definition ends at the last statement token, before any trailing
semicolon, comment or logical newline. Indentation and the next statement
belong to the enclosing parser. Empty segments, compound statements in the
sequence and standalone scalar inline functions stay outside this profile.
The same logical-line boundary is also used for [control suites](#inline-control-suites).

[`InlineSuite.parses_iff`](../../Silmaril/Languages/Starlark/Frontend/InlineSuite/Thms.lean)
relates the entire located statement list and reached token cursor (or first
diagnostic) to independent logical-line rules. The same `lowerCommand` and
`lowerBodyStmt` rules consume this list as for an indented body.
`loweredBody_sequence_cons` and `denoteSeq_iff` expose its order and the
three exact outcomes: only `next` enters the suffix; a return or a fault
keeps the prefix's reached state. `normalizesNestedDefinition_iff`,
`denoteNestedDefinition_iff` and `initializes_iff_runUtf8_of_commands`
apply unchanged, including ordered defaults before installation, live
capture, and publication or the exact reached error state.

The same-source oracle uses the pin above, `syntax.FileOptions{}`, and no
predeclared names. The singleton fixtures still include three unchanged
definition lines from `function.star:73–77`. The sequence fixtures include
an unchanged previously wider Go example, with separate wider and invalid
controls. Checked guards inspect spans and heap/capture behavior without
assuming Go heap layout.

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.InlineSuite.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.InlineSequenceChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/InlineSequenceFixtures.lean /tmp/starlark-inline-multi
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/inline-def-oracle.go" /tmp/starlark-inline-multi)
```

## Inline control suites

Inside a module function, `if`, `elif`, `else`, and `for` use the same
bounded simple-statement list as an inline definition. A branch can mix
inline and indented arms. An `elif` or `else` attaches only at the cursor
returned by the preceding suite. A same-line `; else` is a refused compound
suffix; an intervening layout token is not skipped to find a later arm.
`break` and `continue` in control suites use the existing function-body
parser and still require an enclosing loop, even in an unreachable arm.
Top-level controls, `for`-`else`, compound inline suffixes, and the
standalone scalar grammar are unchanged.

`InlineSuite.parses_iff` certifies the complete located statement list and
`InlineSuite.follows_iff` certifies the arm selection on the reached cursor.
`normalizesBranch_iff` specifies lowering of the test and the two statement
lists or the first diagnostic, regardless of layout. `denoteBranchExpr_order`
and `exec_branchExpr_iff_denoteExpr` give the exact reached test and selected
arm outcome; a false test can enter `elif`, while a true or failing test
skips later tests. `forIn_agrees` and the existing cursor cleanup theorems
apply unchanged to inline loop bodies. There is no new evaluator.

The same-source fixture includes an exact `dict.star:128–132` excerpt with
an observing call, mixed layouts, guard short-circuiting, loop exits and
retained fault effects. Wider Go and invalid-source controls are separate;
checked spans, restored iterator guards and heap facts are not Go claims.

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.InlineSuite.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.InlineControlChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/InlineControlFixtures.lean /tmp/starlark-inline-control
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/inline-def-oracle.go" /tmp/starlark-inline-control)
```

## Lambda expressions

UTF-8 module expressions admit `lambda parameters: body` with ordinary
or [comprehension-bearing defaults](#comprehension-bearing-lambda-defaults),
and a body that can contain nested lambdas and checked list or dictionary
comprehensions. The header uses the
existing formal-parameter grammar with a colon terminator, including
positional defaults, keyword-only formals and both collectors. The body
extends through a conditional expression: `lambda x: 1 if x else 0` places
the conditional inside the closure, whereas `(lambda x: 1) if x else 0`
selects the closure in the surrounding frame. The standalone scalar grammar
is unchanged. A lambda literal inside a default and a bare lambda in a
comprehension filter remain outside the profile. Go uses a separate
no-conditional grammar for the latter.

`normalizesLambda_iff` relates the located header and body to an anonymous
normalized expression or its first diagnostic. `elaborateAssignmentRhs_lambda`
links an appended declaration without declaring a file or local name. Its
body resolves under the existing function layout; default operands resolve
in the defining scope. At execution, `closureExpression_iff` evaluates
defaults in order at the reached expression site and uses `createsClosure_iff`
to allocate the ordinary closure record with live addresses. A failed default
retains its reached heap without allocating the new closure or writing the
destination. The private binding used by expression placement is restored
on every exit. The existing binder, call cutoff and call-time body interpreter
apply to the closure; building it never runs its body.

For a nested body, `normalizesNestedLambda_iff` applies the same ordered
normalization outside a comprehension's bound region. `linksLambda_iff`
appends the anonymous parent after its body declarations; the declaration
indices are not language names. `forwardsThroughLambda` passes on reads
needed only by a descendant, including reads of a child's defaults. The
body's own formals shadow the defining context, and `forwardsLambdaAddress`
reuses the captured cell when no intermediate formal owns it.
`lambdaDefaultAndCaptureAtSite` distinguishes the value saved by a default
read at creation from the address retained for a live body read. Saved
values are not deep copies. `returnedLambda_iff` and
`returnedLambda_defaultError` bridge the existing return and closure rules
on the exact reached state, including an error before a child is published.

The nested-lambda fixture runs the byte-identical `fibgen` declaration at
pinned `function.star:65` with a nonrecursive observing callable. It also
checks forwarding through three lambdas, formal shadowing, saved versus
live values, conditional and short-circuit selection, faults, and recursive
cutoff in a child's defaults. The separate checked-only observations inspect
cell addresses, closure allocation, and caller restoration.

The same-source fixture includes unchanged sections of pinned
`function.star:87–88,137–142` with standalone observing calls, and
separates wider and invalid input from shared observations. Checked-only
controls inspect spans, independent activation cells and closure addresses,
frame restoration, and the recursion cutoff.

### Comprehension-bearing lambda defaults

`lambda items=[x for x in source]: items` evaluates the default only when
execution reaches the lambda literal, before closure allocation. It runs
in the enclosing frame, not in the frame of the lambda's arguments.
The UTF-8 adapter keeps the ordinary header path when all defaults lower
there; it selects recursive placement on the comprehension-position refusal.
It keeps positional then keyword-only order and each operand's application
spans. Defaults containing lambda literals and staged-default literals in
comprehension bound regions remain refused. In particular, this does not
extend the [nested reused-generator profile](#nested-reused-generator-cells).

`normalizesLambda_iff` and `normalizesNestedLambda_iff` cover the ordinary
and staged paths. The resolver uses the named-definition header arrangement,
including which parameters have defaults, and resolves all default reads in
the enclosing context before linking the body. `closureWithDefaults_compile`
then identifies the exact named-definition stage code: each operand runs
once into its private saved binding, and only success reaches the ordinary
closure allocation and binder. A mutable saved value is the original heap
reference, not a fresh value on each call. An explicit argument overrides
the saved value without rerunning the operand.

`stagedLambda_exec_iff_denoteOrder` gives exact operational/denotational
agreement. `stagedLambda_default_failure_after` skips later defaults and
installation after a fault or cutoff at any point in the ordered list;
it restores the caller frame while retaining the already-reached heap.
Checked-only controls inspect the activated body before call completion:
the earlier default's list and effects survive, a shadowed formal and
private binding are restored, the iterator guard is released, and there
is no new closure cell. The byte-identical `staged_default.star` and
`staged_nested_default.star` predecessors now return `[2]`; the additional
pinned-Go controls exercise saved identity, reached branches only, explicit
arguments, and positional/keyword order.

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.LambdaDefaultChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/LambdaDefaultFixtures.lean /tmp/starlark-lambda-defaults
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/inline-def-oracle.go" /tmp/starlark-lambda-defaults)
```

### Comprehension-bearing lambda bodies

`lowerLambdaBody_of_ordinaryComprehension` connects the independent lambda
normalization rules to the existing comprehension clause normalization.
The body is linked to ordinary scoped return code: `createClosure_ignoresBody`
shows that allocation after defaults does not depend on the body, and
`execStagedLambdaReturn_iff` gives exact operational/denotational agreement at
call time. The existing comprehension scope starts the first iterable before
allocating the generator bindings, restores those bindings on success or
failure, and retains the heap and iterator cleanup of the reached computation.
`execStagedLambdaReturn_error` ensures a failing expression skips the return
suffix. A checked-only test inspects a failing activated body before the
outer call can mask a leaked guard or overwritten formal.

Closure literals in bound regions inside a lambda remain rejected except
for the [nested reused-generator site](#nested-reused-generator-cells) below.
The earlier comprehension profile and ordinary lowering path are unchanged.

The differential includes the byte-identical `lambda: [x for x in 0.0]`
from pinned `float.star:22` with a standalone observing call, as well as
unchanged successful predecessor probes. It separates shared runs from Go-only
and invalid controls.

```sh
lake build --wfail +Silmaril.Languages.Starlark.Modules.Resolve.Lambda.Thms \
  +Silmaril.Languages.Starlark.Frontend.Module.LambdaComprehensionChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/LambdaComprehensionFixtures.lean /tmp/starlark-lambda-comprehension
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/inline-def-oracle.go" /tmp/starlark-lambda-comprehension)
```

### Nested reused generator cells

In a lambda body, checked source now accepts a nested list comprehension
of the shape `[[ (lambda saved=y: (y, saved)) for y in row if test ] for row in rows]`.
Both generators bind distinct names; the inner head directly yields a lambda.
Only the inner generator may have filters. Iterables, filters, and the yielded
lambda's defaults and body use the ordinary expression lowerer. The second
iterable is resolved before the inner name enters scope; if it needs a
same-spelled local, the profile rejects it because installing the reused slot
would hide that local. Same-spelled outer and inner generators need distinct
binding identities and are also refused. Neither a single generator with a
lambda head nor more general clause/head placement selects this profile.

At Go pin `4f4267fb140d1e8b91c9bce55cee2f809e8840dd`, the resolver gives
comprehension binders distinct indices in the enclosing function's locals
array (`resolve/resolve.go`, comprehension and `lookupLexical` cases). A
free read promotes a captured local to a cell; the interpreter allocates
those cells once per function activation (`starlark/interp.go`, `CallInternal`).
The compiler writes the item before testing filters, and `SETLOCALCELL`
changes cell contents, not identity. An empty visit executes no assignment.
`internal/compile/compile.go`'s `function` compiles default expressions first,
then loads the capture cells themselves. This explains the unchanged reuse
witness: two closures from different visits return `(2, 2)`, not the
`(1, 2)` obtained by bypassing placement with the former fresh-cell planning.
The separate-invocation witness keeps both results live, includes empty rows
and a last item skipped by the filter, and observes both saved defaults and
the final live item per invocation. The same-name binder and same-spelled
first-iterable controls are Go-only, as are broader clause shapes.

`normalizesReusedGenerator_iff` and `lowerLambdaBody_reusedGenerator` connect
the shape gate and independent operand normalization. The resolver uses
existing lambda linking and composes two scoped list loops: after evaluating
the first iterable, allocate both lexical slots in the outer scope; every
inner visit has its own accumulator and cursor but no lexical allocation.
`exec_reusedGenerator_iff_scoped` and
`exec_reusedGeneratorVisit_iff_denoteOrder` give exact outcomes via the scoped
rules, including the reached heap, caller bindings and iterator cleanup on
fault or cutoff. `reusedGenerator_enter`, `reusedGenerator_write`, and
`lambdaDefaultAndOwnedCaptureAtSite` distinguish allocation, overwrite and
capture from the default saved when each closure was created. This is not an
assertion about Go heap layout or general Go slot lifetime. Activated-body
checks inspect the retained prefix, closure captures and defaults, formal
restoration, and iterator release before call completion can mask leaks.

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Module.GeneratorCaptureChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Thms \
  +Silmaril.Languages.Starlark.Functions.Comprehensions.GeneratorCapture.Thms \
  +Silmaril.Languages.Starlark.Modules.Resolve.Lambda.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  scripts/starlark/frontend/GeneratorCaptureFixtures.lean /tmp/starlark-generator-capture
(cd "$pinned_go_checkout" && GOTOOLCHAIN=local go run \
  "$silmaril_repo/scripts/starlark/frontend/inline-def-oracle.go" /tmp/starlark-generator-capture)
```

## Pinned parser comparison

```sh
lake build --wfail +Silmaril.Languages.Starlark.Frontend.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.Checks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.KeywordOnlyChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.PositionalCollectorChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.LiveSpreadChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.Loader.DefaultCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.SpreadChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ComputedCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ReturnCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.AssignmentCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.PatternAssignmentChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.GlobalPatternChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.SubscriptAssignmentChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.CallStatementChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.LogicalCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ConditionalCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.BranchCallChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ForChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionarySnapshotChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.DictionaryMutationChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.ListDisplayChecks \
  +Silmaril.Languages.Starlark.Frontend.Module.TupleDisplayChecks +Silmaril.Languages.Starlark.Checks
scripts/starlark/frontend/run.sh
```

Use the repository Lean toolchain, Git, and Go 1.25 or newer. The oracle feeds
Go the same fixture strings as Lean and checks syntax acceptance with
zero-value `syntax.FileOptions`. The fixtures cover delimiter continuations,
explicit joining with LF, CRLF, and CR, ignored blank and comment lines,
multiple EOF outdents, and mismatched dedents. Both parsers accept inline tabs
and reject form feed and a backslash followed by a space. The module controls
also compile the same Go syntax trees and run successful programs with an
empty host. They compare integer `out` exports, default evaluation,
validation errors, and runtime errors with `out` still unbound. The
observations cover selected bindings and error phases. The Lean residual heap
and Go partial globals remain outside the comparison.

Shared fixtures check nested spread values and binding failures. Competing
errors show that the callee read precedes operands, the named operand precedes
`*`, `*` precedes `**`, and evaluation errors preempt expansion. Other fixtures
show mapping expansion takes precedence when both spread values are invalid.
Go-only controls use mutation and a call in callee position to observe the
callee and four operand groups running once in order. Operand effects survive
reached spread and binding errors. A failed computed callee retains its own
effect and prevents outer operand effects. Go-only controls also check the
rejection of named operands after `*` and `*` after `**`.
[Shared spread checks](../../Silmaril/Languages/Starlark/Frontend/Module/SpreadChecks.lean) · [Go effect controls](../../scripts/starlark/frontend/spreads.go)

The pinned Go scanner accepts significant tabs. The fixtures observe one tab
or a space plus a tab aligned with eight spaces, and two tabs aligned with
fifteen spaces. Dedenting from sixteen spaces to two tabs fails in Go. The
Lean frontend rejects significant tabs under the core rule. Go also admits
`0b` integers and the name `assert`. Its syntax pass accepts an unassignable
scalar target, duplicate parameter names, top-level `if`, and top-level
`return`, with validation handled separately from syntax. The Lean frontend
reports those errors at its source boundary.
[Go scanner][go-scan] · [Oracle driver](../../scripts/starlark/frontend/run.sh)

## Next parser boundary

- Lambda literals in defaults and broader generator-region closure placement remain separate.
  Extend the normalized module adapter with additional call positions.
  Broader load spellings and
  positions can extend the leading-load profile.
- Extend attribute selection beyond the admitted list and dictionary methods, including discovery.
  String formatting, bytes and set carriers, and lambdas have separate
  evaluation and validation prerequisites.
- Extend literal validation for
  decimal literal spellings beyond the checked exponent budget. Add Unicode
  letter and decimal-digit classification for identifiers and carry nested
  source locations through the eventual module adapter.

[spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#lexical-elements
[dict-display-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionary-expressions
[comp-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#comprehensions
[assignment-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#assignments
[go-assignment-leaves]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1245-L1292
[go-comp-loop]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/internal/compile/compile.go#L1780-L1804
[go-field-store]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L665-L684
[augmented-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#augmented-assignments
[repetition-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#arithmetic-operations
[go-tuple-repeat]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L1145-L1155
[functions-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#functions
[mutation-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#iteration
[go-comp-resolve]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/resolve/resolve.go#L686-L712
[layout-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#special-tokens
[go]: https://github.com/google/starlark-go/tree/4f4267fb140d1e8b91c9bce55cee2f809e8840dd
[go-scan]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/scan.go#L495-L658

[spec-dot]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dot-expressions
[spec-append]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#list%C2%B7append
