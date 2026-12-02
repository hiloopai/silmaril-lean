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
tuple elements, dictionary keys in insertion order, or lazy range
values. For each item, each sequence node checks its arity before writing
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

Text coverage is limited to name leaves and indented suites inside
module functions. The standalone scalar parser, inline suites, and
attribute and subscript targets remain separate. Function suites also
use these patterns in [standalone assignments](#standalone-pattern-assignments).
[Loop agreement](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Normalized binder](starlark-functions.md#loop-target-patterns) · [Lean controls](../../Silmaril/Languages/Starlark/Frontend/Module/ForChecks.lean) · [Go guard and write controls](../../scripts/starlark/frontend/loops.go) · [Pinned prose](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#for-statements) · [Pinned Go target grammar](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/parse.go#L282-L301) · [Pinned Go unpack instruction](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/interp.go#L508-L533)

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

Parenthesized scalar expressions and grouped subscripts can serve as
callees. Attribute lookup remains outside this grammar. The normalized checker and evaluator
handle callable values, binding, runtime errors, and the existing restriction
on recursive closure invocation.
[Computed call checks](../../Silmaril/Languages/Starlark/Frontend/Module/ComputedCallChecks.lean)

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
| String | Integer byte offset, with a negative offset counted from the end. The selected byte has to decode as UTF-8. |

Pinned Go uses signed 32-bit sequence offsets via `AsInt32`. Lean uses
exact integers, so it can read an in-range offset of `2147483648` from
a sufficiently long lazy range. Dictionary lookup follows key semantics
without that width restriction. Go also returns a single byte of a string
even when that byte cannot stand alone as UTF-8. The checked string profile
reports `invalidIndexUTF8` in that case. Same-source controls cover both
differences alongside the shared success and first-error cases.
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
| String | Selected UTF-8 bytes decoded as an immutable string |

Pinned Go accepts the same carriers plus bytes and host `Sliceable`
values. Go can reuse the backing array of an immutable tuple at unit
stride. For explicit bounds and strides, Go uses signed 32-bit
conversion and composes range descriptors with host `int` arithmetic.
Lean uses exact integers. Go permits byte fragments in string results,
while Lean raises `invalidSliceUTF8` if the selected bytes cannot be
decoded. The shared source tests exercise the width and UTF-8 differences,
with separate checks for result aliasing and the reached heap. A slice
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
indexed augmentation. Module-level name augmentation and staged
comprehension operands have separate policies.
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
suite source order. Multiline suites may nest. Top-level `if` and inline
suites remain outside the profile.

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
| `in`, `not in` | Lists and tuples through element equality, dictionaries through canonical key lookup, strings through contiguous substring search, and ranges through exact integer offsets |

The concrete numeric text profile supplies integers. The normalized
comparator also handles existing binary64 values. String and range
membership reject wrong needle types after both operands succeed. Shared
sources check UTF-8 substrings, signed strides, exclusive stops, wide needles
and reached operand effects. The byte-fragment fixture reaches a slice error
in Lean and a substring hit in pinned Go. The wide range needle hits in Lean
and misses in pinned Go. The checked dictionary profile reports unhashable
key use as an error. Go discards the mapping lookup error and observes a miss.
[String and range policies](starlark-lists.md#string-and-range-membership) · [Dictionary lookup profiles](starlark-lists.md#dictionary-membership-and-lookup-profiles)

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
can differ. String `%` formatting and set carriers of bitwise tokens remain
open. The dictionary pair has a separate dispatch for `|` and `|=`. Indexed
and name augmentation also retain in-place list extension for `+=`.
[Core spec](https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#arithmetic-operations) · [Pinned Go operators](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/eval.go#L748-L1025) · [Pinned Go remainder](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/value.go#L534-L552) · [Numeric proofs](../../Silmaril/Languages/Starlark/Binary64/Arithmetic/Thms.lean) · [Binary64 value profile](starlark-builtins.md#resolved-binary64-values)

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
Bytes remain outside this slice.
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
The standalone scalar parser stays call-free. Collection displays at the
root of parameter defaults remain outside the frontend profile.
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

A comprehension can be the immediate right-hand side of a module or
function name assignment, or the immediate operand of a function return.
It starts with a list element or a dictionary key/value head, followed
by a required `for` and any sequence of further `for` and `if` clauses.
Targets use the existing name, tuple and list pattern grammar. Heads,
iterables and filters use ordinary module operands. Parentheses around
a conditional iterable or filter distinguish it from a clause boundary.

```starlark
x = [2, 3]
pairs = [(x, y) for x in x if x > 1
         for y in [x, 0] if y]

def frequencies(items):
  return {key: count for (key, count) in items if count}

out = frequencies([("a", 1), ("b", 2), ("a", 3)])
```

The first iterable reads the enclosing block once. The head, guards and
later iterables use a separate lexical block containing all generator
names. They see writes from earlier clauses and iterations. A read of a
later binder before its first write raises the uninitialized-local error
even when the enclosing block has a name with the same spelling. The
bindings never enter the enclosing block or its exports. The frontend
lowers each clause in order and retains application spans in textual
order, including the head before the clauses.

`moduleComprehension_agrees` and `returnComprehension_agrees` start at a
located comprehension with successful lowering and lexical elaboration.
They tie the selected ordinary assignment or return code to the exact
independent operational and denotational outcomes. Function-local name
assignment uses the same checked RHS elaboration and the local destination.
The accumulator is allocated before the first iterable. Each reached
dictionary emission evaluates the key, then the value, then checks and
inserts. Equivalent keys replace the value in its original position.
On failure, later work is skipped, active cursors are released and the
destination keeps its prior binding. `initializes_iff_runUtf8` covers
publication and the reached state after successful UTF-8 intake.
The Lean checks inspect the heap and the
retained accumulator prefix. Pinned Go checks the same sources for
selected values, ordering, first errors and reached mutations.

Lean initializes fresh comprehension locals on each visit. Go retains
the locals for a comprehension site within the enclosing activation.
The revisit control reads a later binder before writing it on the second
visit and reports Lean's uninitialized-local error. Pinned Go uses the
earlier value and completes. The core spec places all generator binders
in the same comprehension block except for the first iterable. The shared
Python controls avoid reads of later binders before their clauses.

Remaining text positions include grouped or nested comprehensions,
comprehensions used as head or clause operands, call arguments, tests,
subscripts, pattern and indexed assignment, and parameter defaults.
Attribute and subscript leaves in generator targets require separate
store rules. The normalized expression grammar already supports several
of the remaining operand positions.
[Pinned spec][comp-spec] · [Pinned Go resolution][go-comp-resolve] · [Checked rules](starlark-functions.md#list-comprehension-assignment) · [Source proof](../../Silmaril/Languages/Starlark/Frontend/Module/Thms.lean) · [Controls](../../Silmaril/Languages/Starlark/Frontend/Module/ComprehensionChecks.lean)

### Leading loads and UTF-8 graphs

The module frontend accepts `load("label", "export")` and renamed imports
such as `load("label", local_name="export")`. A load requires at least one
import, preserves operand order, and permits a trailing comma. Labels and
export spellings use simple unescaped single- or double-quoted strings.
Export and alias names use the frontend's ASCII identifier profile. Parsed
syntax retains half-open spans for each load, its label, and the exported and
local names. The normalized command retains the whole load span. The existing
validator rejects private exports and conflicting bindings.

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

The lexer retains the contents of simple unescaped quoted strings for load
operands and mapping spread keys. It identifies the closing delimiter and defers content and escape
validation for other quoted literals. Non-ASCII characters outside
comments and quoted literals are possible name characters pending Unicode
category checks. `exhausted` is an internal recursion guard bounded from input
length and token count.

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

- Add inline suites and nested definitions.
  Extend the normalized module adapter with additional call positions.
  Broader load spellings and
  positions can extend the leading-load profile.
- Extend comprehension text to nested operand and default positions using
  the checked placement grammar and the documented fresh-local profile
  on revisits.
- Add attribute selection with bound-method values and call agreement.
  String formatting, bytes and set carriers, and lambdas have separate
  evaluation and validation prerequisites.
- Finish literal validation and decoding for strings, bytes, escapes, and
  decimal literal spellings beyond the checked exponent budget. Add Unicode
  letter and decimal-digit classification for identifiers and carry nested
  source locations through the eventual module adapter.

[spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#lexical-elements
[dict-display-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#dictionary-expressions
[comp-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#comprehensions
[go-comp-resolve]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/resolve/resolve.go#L686-L712
[layout-spec]: https://github.com/bazelbuild/starlark/blob/c0af0ea03dc90d3bbc021394b693e6957cc15030/spec.md#special-tokens
[go]: https://github.com/google/starlark-go/tree/4f4267fb140d1e8b91c9bce55cee2f809e8840dd
[go-scan]: https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/syntax/scan.go#L495-L658
