# Seeded execution for checked Python modules

`Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded`
consumes the checked instruction stream from the ordinary module-call
compiler. Callers opt in by passing a `Core.Module.SeededCall.Namespace`
to `Seeded.run`. Module bindings and builtin bindings remain separate
throughout execution. The ordinary module runner has its own entry point.
[Seeded entry](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/Defs.lean)
· [Closed host-free calls](python-module-seeded-call.md)

The seeded profile admits integer literals, global reads, single-name
assignments, truth assertions, and fixed-positional calls to the closed
descriptors. Calls also accept exact Boolean literals as positional operands.
A call can discard its result, bind it after success, or use
it as a direct assertion condition. An argument may itself be a named
call with literal or name operands. The runner saves the outer callee
first, evaluates arguments from left to right, and invokes the saved
value only after every argument returns. An instruction failure keeps
its incoming module bindings and skips the remaining instructions.
[Python evaluation order](https://docs.python.org/release/3.12.13/reference/expressions.html#evaluation-order)

For message-free `assert not test`, the seeded runner uses the same
operands as a positive assertion.
It evaluates the operand once, then checks for a false value. A
failed operand read keeps its defined error, and a truthy operand
raises an empty `AssertionError`. Both paths preserve earlier module
bindings.

Scalar equality evaluates its left and right operands in order and uses
the ordinary module's integer and Boolean comparison. The Boolean result
can be bound, tested, or used in a later scalar comparison. Boolean
literals are admitted inside equality. Equality on `None`, exception
classes, and helper values is unsupported. Arithmetic and standalone
Boolean literals remain outside the seeded operand profile.

The runner handles the checked stream at module instruction granularity.
A module-level function can be published as the same empty-capture
function value used by the ordinary runner. Publication checks its code
reference and layout in the compiled ordinary table. The binding shadows
builtin fallback, and publication leaves every other binding and the
ordinary heap intact. A missing key or mismatched layout reports the
exact module `publicationFault`. `run_publication` and
`run_publication_fault` give the exact continuation or residual state.

A direct named call to the typed exception-expectation helper can run a
function published earlier in the same module execution. The callback
must have zero positional parameters and receive zero arguments.
The runner uses the ordinary call and delivery path with the current
module-first namespace and shared heap. Integers, Booleans, `None`, and
ordinary functions can cross the lookup boundary. A read of a seed-only
class, helper or builtin descriptor is unsupported, including when the expectation would
have caught a genuinely missing name.

After a matching defined exception, the helper returns `None` and records
the caught error. An unmatched exception propagates. A normal callback
return raises the helper's configured missing-exception diagnostic.
An executor fault or a live prefix at the explicit fuel limit
stops module execution with its own outcome and retains the current heap.
The closed dispatcher still handles closed callbacks. Ordinary callbacks
in nested helper calls and constructing exception instances remain unsupported.

A flat zero-argument call used as a statement can invoke a checked
zero-parameter ordinary function. The resolved descriptor must occur in
the same run's successful-publication ledger. The callee comes from the
current module-first lookup, so rebinding and aliasing follow that lookup.
The call uses the same ordinary preparation, namespace projection and
heap as the callback path.

For both entries, `runWithFrameBuiltins` uses the frame's captured object
for builtin fallback **after** the already selected function enters. The
module still resolves the callee, expectation type and arguments against
its own namespace. Pending global writes remain visible to the executor;
terminal observation replays them even when the invocation fails. A
missing captured name delivers `NameError`; a present unprojectable entry
refuses instead of consulting ambient stock or passing a fabricated `None`.
The expectation matches the actual delivered exception, not the lexical
error that might have occurred with a different provider. Publication,
binding and fuel checks are unchanged. This rule does not extend result,
argument or protected-call profiles that dispatch through other adapters.

A flat factory assignment accepts the live descriptor of a function
published or bound as a factory result in this run. It takes up to three
exact positional integers in declaration order, or one exact `None`.
The singleton `None` case is restricted to the checked factory-result path;
it does not enter tuple, class or float result adapters. Its checked body
returns a closure created in a private local, either directly or through
at most two local wrapper calls. The runner reads the live callee and
evaluates the arguments before invoking it. A successful closure result
writes the module destination and records the exact descriptor and
reached heap. Its captures keep the original cell identities; a parameter
bound to `None` is initialized, not an unbound slot. The
`invokeFlatCall_noneFactory` theorem identifies the selected Ordinary
invocation, and the refusal theorem excludes non-factory rows. The source
compiler transports literal `None` only as the sole operand of a flat bound
call. It does not add it to discarded, assertion, mixed or nested literal
argument forms; the resolved value still uses the call's existing checks.

A checked closure return can construct a flat tuple from exact integer,
Boolean and `None` literals and reads of local, captured or live global
names. The executor visits the items in source order before checking
that the payload is scalar. Ordinary and Finite delivery carry the
ordered values through saved frames with the reached cell heap.

Seeded result binding admits an explicitly tuple-returning body with
the same-run publication, live callee and bounded integer argument
checks used by the flat call adapter. The successful binding and receipt
carry the same scalar tuple payload. This profile tracks tuple contents.
Object identity, methods, recursive tuple contents and tuple-aware
helper calls are separate profiles.
Run the focused comparison with CPython 3.13.5 using
`python3 -I scripts/check-python-closure-tuple-return.py`.

A nested module call saves its outer callee before evaluating arguments.
A direct zero-argument argument call can use the published selector.
When the saved outer callee is the integer equality helper and its result
is discarded, an argument can also call a closure saved by a factory
assignment in this run with no arguments or one integer. The ordinary
invocation uses the live namespace and the saved closure's cells. The runner carries the
reached heap and any settled receipt to later arguments and then invokes
the saved helper through the closed dispatcher.

A settled call records one receipt with an empty caught field. Defined
errors and seed-only operand lookups retain the current bindings and skip
the tail. The latter yield unsupported. A faulted or live executor state
preserves the exact residual heap and yields `directCallFault` or
`directCallFuelExhausted` with no settled receipt. The default limit is
1000 ordinary transitions per invocation.

A module `co_varnames` assertion reads the current receiver once using
the seeded module-first resolver. A module binding masks the builtin
even when the module value cannot be inspected. The assertion shares
the ordinary checked CPython 3.13.5 tuple and exact code-point
comparison. False membership, including in an explicit empty tuple,
raises an empty `AssertionError`. A missing receiver raises
`NameError`, an unprofiled tuple or receiver is unsupported,
and an invalid code key or layout gives a metadata dispatch fault.
The step carries forward the namespace, heap and earlier receipts
without a call receipt of its own.

The same live receiver rule applies to positive text membership assertions
on `f.__code__.co_cellvars` and `f.__code__.co_names`. They read the owned-cell
names or the CPython 3.13.5, optimize-zero name table already certified by
the linked compiler. These reads do not call `f`, inspect its cell contents,
or create a code or tuple object. Missing metadata and wrong name-table
versions stay outside Python exception delivery; a missing receiver and
false membership remain `NameError` and an empty `AssertionError`.
See the [pinned scope and rebinding differential](../../../scripts/check-python-module-code-metadata.py).

`Observation.calls` records evaluated argument calls in order, then the
settled outer receipt. A missing outer name emits no nested-call receipts.
Each receipt carries the result and any caught error, including typed
integer-pair and Boolean-pair payloads on closed assertions and the empty payload on an
ordinary assertion. Executor faults and exhausted prefixes emit no
settled call receipt.

`run_preserves_builtins` proves that execution preserves the supplied
builtin table. `failing_instruction` gives the exact residual and trace
on failure. `observeArguments_iff` relates the runner to ordered argument
evaluation rules with a first-failure rule. `observeNestedCall_missing`
and `observeNestedCall_failedArguments` give the exact failure outcomes
before outer dispatch. `invokeCall_published`, `callback_path`, and
`callback_delivers` connect callback admission, the ordinary labelled path,
and the existing expectation delivery rules with the precise residual heap.
`run_directDiscard` gives the exact receipt, continuation and residual
state for a direct call. `run_directDiscard_unsupported` gives the
unadmitted descriptor or parameter boundary.
`SeededCall.runObserved_result` and `Expectation.caught_iff` characterize
closed execution and the catch payload.
[Runner theorems](../../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/Thms.lean)


## Module tuple `for` and integer-guard `while`

A module `for name in (<signed integer literals>)` can use up to eight
items and two nested loop levels. The checker witnesses each name binding
and admits an effect-free scalar guard, integer assignment, assertion,
`pass`, `if`, and `break`/`continue` in their suite. Two-term `and`
short-circuits and `<=` checks exact integer tags. Dynamic iterators,
linked function bodies, destructuring, and arbitrary calls or mutations
are not part of this profile.

Ordinary and Finite use the same stepper as Seeded. Each item writes the
live module name before entering its body; an empty iterable never writes
it. Break drops only the innermost iteration and bypasses its `else`;
continue resumes that iteration's remaining items. Exhaustion runs `else`
with its loop frame already removed. Each step preserves the reached
namespace and heap, and produces no call receipt. Seeded uses its supplied
fuel for this stepper and reports `tupleForFuelExhausted` separately from a
Python exception or unsupported operands. An explicit captured builtin
object stays the fallback for loop reads when one was supplied.

The same cursor accepts a checked `while left > right` with live exact
integer operands, integer subtraction in its assignment suites, and
integer `>`/`>=` tests in the loop suite. A normal body or `continue`
returns to a fresh guard evaluation on the reached state. False enters
`else` without an iteration frame; a guard error does not enter `else`.
Mixed `for`/`while` nesting uses the same two-active-loop limit and nearest
iteration frame. While termination is bounded by runner fuel, not an
assumed number of iterations; Seeded uses the same `tupleForFuelExhausted`
observation for this shared cursor. Literal `while True` also uses that
cursor and the same depth/fuel limits, without admitting other new loop
conditions. Within the checked suite, a module name can be assigned a
literal text value and tested with `name == "literal"`. Text constants
and live text operands are bounded to 128 code points. The guard reads
the current frame once and compares code points exactly, even for
surrogates; a missing name is a Python error, whereas out-of-profile
values and bounds are model refusals. Text writes invalidate receiver
hints like integer writes.

Inside these loops, a checked `try/finally` without handlers holds a
pending normal, break, continue, or Python-error completion while its
cleanup runs on the reached state. Normal cleanup preserves that pending
completion; abrupt cleanup replaces it. An exit from an inner loop in
cleanup belongs to that inner loop and does not replace an enclosing
pending exit. Unreached statements after an exit are still checked. Model
refusals skip cleanup, and a fuel cutoff retains the live cursor rather
than delivering a Python exception.

A protected module suite on this cursor can have one `except Name:` arm,
without a target. A failed body looks up that name at the point of
selection and uses the existing stock exception class matcher. A missing
or invalid filter replaces the body exception; a nonmatching filter
propagates it unchanged. Only normal body completion enters `else`.
An error in `else` or the arm cannot reenter the same handler. A bare
`raise` sees the nearest active handler or cleanup exception, and raises
`RuntimeError` if there is none. Finishing an inner handler restores the
outer active exception. Classes come from the caller's namespace or
captured builtin object, never implicit provisioning. This cursor does
not model handler targets, class tuples, or exception context objects.

The [tuple-loop differential](../../../scripts/check-python-bounded-tuple-for.py)
and [integer-guard differential](../../../scripts/check-python-integer-while.py)
compare the unchanged `testfor1.py`–`testfor4.py` and `testwhile1.py`–
`testwhile4.py`, including exact physical prefixes, with CPython 3.13.5.
Controls exercise ordered name reads and writes, nested exits, exhaustion,
short-circuiting, and reached cutoff state. The
[loop/finally differential](../../../scripts/check-python-loop-finally.py)
checks seven unchanged `testloopfinally` pins, their physical prefixes,
and cleanup precedence, reached state and cutoffs inside cleanup. The
[text-loop differential](../../../scripts/check-python-text-loop-finally.py)
checks both unchanged `while-break-finally.py` and
`while-continue-finally.py`. Their final assertion succeeds in both
existing legacy helper placements; empty builtins reaches the same
`chk = 100` before failing to find `___assertEqual`. The
[typed handler differential](../../../scripts/check-python-protected-handler.py)
compares `testloopfinally1.py`, `testloopfinally5.py` and `testtry12.py`,
with true-empty inputs and with explicitly supplied classes in each
placement. It also checks selection failures and a cutoff inside an arm.

## Linked returns through `finally`

A linked function can run a checked, straight-line `try/finally` using the
same protected-suite actions for local and cell stores and assertions.
Explicit global stores use the existing live global-write overlay. A
return evaluates its operand once in the current frame and saves the
actual value. Cleanup runs in the reached frame: ordinary completion
restores the saved return or Python error, while a cleanup return or
error replaces it. Bare `raise` in cleanup sees a pending Python error,
not a pending return. Profile faults do not run cleanup.

Each reached action advances the cursor once. A cutoff inside cleanup
retains both its pending completion and the reached writes, without a
completed Seeded receipt. On completion, the existing caller unwind
and result transport run unchanged. Ordinary and Finite share the
cursor, with a proof that the finite step projects to the ordinary
step. This slice does not add linked iterators, nested protected suites,
handlers in the returning suite, or new provisioning.

The [linked return differential](../../../scripts/check-python-linked-return-finally.py)
checks the unchanged `testfuncfinally2.py` and `testfuncfinally3.py`,
their physical prefixes, and reached state and frame controls against
CPython 3.13.5.

## Single-name deletion in a checked module `try`

The exceptional-suite checker accepts `del name` for one resolved module
binding. It uses the same deletion operation as top-level `del`: it does
not consult builtins to decide whether a binding exists. A reached miss
raises `NameError` before the next statement. The surrounding `try` still
owns handler cleanup, `else`, and `finally`; deleting a handler target
explicitly does not cancel its implicit removal on arm exit. Ordinary
handler cleanup exposes an existing builtin of the same name after
removing the module binding; an already deleted target is harmless.
Attribute, item and multiple-target deletion are not added by this rule.

The unchanged whole `testtry15.py` completes under the existing stock
module supplies: `raise TypeError` reaches its handler, which deletes `e`,
and the module finishes with `e` absent. The empty, legacy, and narrow
recipes still deliver the missing `TypeError` lookup. The module provider
is the same in the stock projection and split-provider runs; there is no
entered child frame in this pin. Run the
[CPython differential](../../../scripts/check-python-try-delete-name.py) with
`--corpus /path/to/pinned/rigorous --output /path/to/evidence.json`.

## Exact stock exception-class assertions in a module `try`

A checked suite can assert `caught.__class__ == expected` without a
message, where both names resolve in the module. The runner reads the
receiver first and takes the exact class of the reached stock exception
instance, not the handler's filter. It then reads the expected name and
compares two classified stock classes. Either lookup can deliver a
`NameError`. An unclassified receiver or expected value gives a model
refusal, not an inferred attribute error or a false comparison. No
context or cause chains, custom descriptors, or rich comparisons are
added by this rule.

The unchanged `testtry4.py` (`raise Exception`) and `testtry5.py`
(`raise Exception()`) complete with the existing broad stock module
supplies. Empty, legacy and narrow recipes still miss `Exception`
before entering the handler. The [`CPython comparison`](../../../scripts/check-python-exception-class-test.py)
checks both whole inputs, the exact subclass of a caught instance,
lookup order, and the reached namespace through handler cleanup.

## Linked return in a bare handler’s `else`

For a single bare arm and a straight-line `else` containing a return,
linked functions reuse the same cursor and checked frame operations.
Only normal body completion enters `else`. A Python error from the
body enters the arm with that exact error active; a return or model
fault bypasses both. The arm and `else` cannot catch their own failures.
A completed arm discards its active error and continues at the tail;
return operands are evaluated in the reached frame before unwinding.
Live cutoffs in either arm preserve the reached frame and writes without
a completed Seeded receipt. This checker does not add typed filters,
bound targets, nested protected suites or exception provisioning.
The [pinned `elseReturn.py` differential](../../../scripts/check-python-linked-bare-else.py)
checks these boundaries against CPython 3.13.5.

## Remaining call and closure inventory

### Re-ranked after the two starred/defaulted lambda fixtures

At the #8562 checkpoint, both 536-pin matrices have 55 intake refusals,
310 compiler refusals and 171 admissions. Intake is a separate gate:
38 first diagnostics are augmented assignments (24 are name-target
addition in a nested scope), six are `with`, four are imports, three
are starred targets, three are constants and one is a slice. Admitting
an AST shape alone is not evidence of execution.

A diagnostic replay on this inventory groups compiler refusals into
148 generic scalar expression/statement profiles, 57 module class
profiles, 30 linked function-body shapes, 19 parameter profiles,
19 generators, and 37 other cases (including three required import
manifests). These are first reported compiler diagnostics, not counts
of independent runtime obligations. Prefer the named saved-default
return pair below, then separate remaining keyword/variadic binding
from linked bodies, class construction, and suspension/iteration.
Generic expression/statement counts need further prefix or reached
probes before selecting one rule.

The widest existing supplemental profile finishes 167 of its 171
admitted rows. The two lambda rows already finish with their matched
explicit inputs; the alternate frame-builtins profile is not that
experiment. `testfunctions2.py` needs an explicit `len` in its captured
builtins dictionary, not a fallback to the ambient stock seed.
`support_exception.py` deliberately raises `TypeError` after `s = 1`.
Default missing helpers, stock classes, and builders are not semantic
coverage deficits. The ranked probes already close earlier closure
factory/default cases, and the explicit prepared `types` manifest
[distinguishes class provisioning from real class behavior](python-source-module-entry.md#prepared-stock-types-profile-cpython-3135):
`testclasses5.py` can finish in Ordinary, and `testclasses6.py` has an
expected terminal assertion in Ordinary and a separate Seeded native-call
refusal. The manifest is not installed implicitly.

### Earlier ranked progression

The fixed corpus after #3147 has 360 compiler rejections among historically
compiled inputs. Of these, 176 contain a function declaration or lambda.
The ranking below uses complete ASTs and CPython 3.13.5 execution. The
ordinary reference and empty-seed reference both omit helper bindings.
The checked factory path now covers the two successive result bindings
in rank 1. Closure arithmetic and final global-call lowering close the
named-definition input. Checked nested lambda lowering uses the same
factory path for the lambda input.

| Rank | Pinned shapes | Whole-input outcome and remaining prerequisites |
| ---: | --- | --- |
| 1 | `mixed-freevars-and-cellvars.py` and `lambda4.py` each assign the result of a three-integer factory, then call that saved result with three integers to obtain a second closure. | The empty reference raises the missing-helper `NameError` after both writes. Builtin and preamble references finish normally. The named-definition row uses closure multiplication and a final call through a live global. The lambda row lowers three nested function blocks and uses a zero-argument escaped call inside the equality helper. |
| 2 | `lambda1.py`, `lambda2.py` and `lambda3.py` construct factories with lambdas. | Both supplied profiles finish normally. The empty profile reaches the missing helper after binding the resulting closures. The first uses a fixed nested lambda chain. The second uses a checked final call to a lexical lambda and forwards its captured cell. The third binds one exact `None` through the checked factory adapter and reads `global_x` live in the returned function. |
| 3 | `nesting-plus-free-ref-to-global.py` assigns a declared global in an outer factory. | The checked writes reach the one module namespace from both factory calls. The byte-exact pin completes in both supplied helper placements, and the empty reference reaches the missing helper after the writes. |
| 4 | `testfunctions8.py` compares named call results in assertions. `testscope1.py` immediately calls a returned closure inside an assertion. | Both complete normally in CPython. `testfunctions8.py` now completes unchanged in Ordinary: `h` evaluates `assert b() == False` on line 7, and the existing module assertion path handles lines 10 and 12. Seeded now also completes the unchanged file. It binds `c` on line 9 and uses the live escaped closure for the flat nullary calls in the Boolean and integer equality assertions on lines 10 and 12. `testscope1.py` now completes unchanged in Ordinary and in the tested Seeded profiles. Its line 8 uses a checked nullary factory and the actual returned callee; Seeded does not resolve or run the message on a true comparison. |
| 5 | `testfunctions11.py` omits two trailing literal positional defaults after six supplied values. | The unchanged file now completes in Ordinary and all tested Seeded profiles, as in CPython. Line 1 lowers its three comparisons as ordered assertions; line 3 enters with `[1, 2, 3, 4, 5, 6, 4, 5]`. Seeded uses a separate checked publication ledger and the same Ordinary suffix binder for a flat discarded call. Larger default and unpacking rows also require tuple, mapping or exception semantics. |
| 6 | `testfunctions1.py` first spreads a live list in `assert a(* z) is None`, then protects `a(* 5)`. | The byte-exact prefix through line 6 completes in Ordinary. The first complete protected prefix (11) and the whole pin now compile. Default Ordinary raises `NameError` at the live `TypeError` filter, after the line-5 entry and list allocation, because it supplies no exception classes. With that stock filter explicitly present, the first handler sets `x = 3`; the existing second protected arity error sets `x = 4`, and the whole pin finishes. Seeded still refuses line 5 before a call receipt. |

Rank 6 extends the completed 1–5 inventory with the fixed-signature
positional preparation gap, not a new binder. The sibling
`testfunctions5.py` first refuses its line-1 keyword-only declaration
(`functionBody parameterProfile`); `testfunctions3.py` first refuses its
second protected suite, which calls `c(x=5)`; and `testfunctions2.py`
first refuses its variadic function body (line 2). These are separate
from the live-list prerequisite.

The byte-exact `original/lambda-py/python-reference/scope/lambda3.py` pin
(SHA-256 `09f22efd6315699efa72133e67a35340cb7385c2d8b99dbc665400ba6d65dc37`)
previously refused during lowering at line 3, `inc = f3(None)` (`callOperand`).
Both legacy Seeded helper placements now finish normally. Ordinary without
helpers and Seeded with an empty namespace bind `inc` and then raise
`NameError` for `___assertEqual`. This changes standard replay coverage
without implicitly provisioning stock `types` for the class fixtures.
Use `python3.13 -IB scripts/check-python-none-factory.py <corpus> <output>`.

The rank-5 Ordinary prerequisite checks undecorated top-level definitions
with up to eight unannotated positional formals and a nonempty trailing
suffix of exact integer literals. The compiler and checked module publication
use the same suffix profile: its length fits the positional layout, with no
separate cap on the number of defaults. The linked definition saves the values with its ordered
parameter layout. Dispatch selects the live function, evaluates supplied
operands in order, checks arity, and fills only the omitted suffix before
writing callee slots. Aliases use the original definition; owned formal
slots receive the same values as fast locals. Arity is the existing
structured Python TypeError, not exact CPython diagnostic text. The profile
does not allow computed defaults, `__defaults__` mutation or observation,
keyword/unpacked calls, or nested default declarations.

Seeded records the exact descriptor on successful publication of this
profile, separate from its fixed-arity and escape ledgers. The flat module
discard consults the saved ledger: it selects the live callee and
resolves supplied operands in order, then passes up to nine exact integers
unchanged to the Ordinary invocation (the ninth can exercise excess arity).
No adapter supplies placeholder/default arguments or checks for exact arity
before the shared binder. An old alias still selects its own saved suffix.
Finished invocations use the existing receipt projection; faults and fuel
cutoffs preserve reached writes and heap without a completion receipt.
Result binding, callback, protected and nested-operand entries are not
newly authorized. Code already running in Ordinary still uses Ordinary
body dispatch for its reached calls. No namespace or seed provisioning changes.

Run `scripts/check-python-saved-positional-defaults.py` with CPython 3.13.5,
`--corpus <programs>` and `--output <json>` for the hash-checked cutoffs and
paired controls. `scripts/check-python-seeded-saved-defaults.py --output <json>`
checks the discarded call, structured errors, effects and refusal boundary.

A module assignment can also publish a lambda with that same literal-default
signature when its body returns one of its own positional formals directly, or
returns a nonempty tuple of at most three such reads. The checked suffix is
stored in declaration order in the lexical code row. The tuple case reuses
ordinary tuple-body checking and lowers to the existing tracked-tuple operand:
reads stay in expression order, and each successful scalar tuple return has a
fresh heap identity, including when the call discards the result.
These exact integer literals require no runtime reads or writes at definition
time; publication does not enter the body, allocate a frame, or emit a call
receipt. The lambda uses the same existing call routes as a checked `def`:
Ordinary uses the shared binder, and Seeded consults the saved ledger only
on the flat integer discard route and the bounded helper actual described
below. This adds no Seeded authorization for binding a result or asserting
on a call. Signed
unary expressions, general default expressions, collectors, other body
shapes and default-object introspection remain outside this slice. The
unchanged `lambda_defaults.py:2` and `lambda_stararg.py:2` publish `f1`.
`lambda_defaults.py:8` also checks and links `f2`. In an empty seed the
unchanged prefix still stops at the earlier missing `___assertEqual`, before
publishing `f2`. With the explicit legacy equality helper it enters `f1`
with `11`, then with the override `22`, and publishes `f2` without entering
it. At this initial saved-lambda slice neither whole file was admitted. Run the
`scripts/check-python-literal-default-lambda.py` and
`scripts/check-python-literal-default-tuple-lambda.py` controls with CPython
3.13.5, `--upstream <corpus>` and `--output <json>`.

The helper bridge is only for a top-level discarded call whose selected
value is the explicit legacy equality helper. Its first actual is a named
call with zero or one literal integer actual; its second actual is a literal
integer. The bridge uses the same resolved, same-run saved descriptor check
and Ordinary binder as discard, with no extra frame-builtins path. It saves
the outer descriptor before looking up the inner one and uses the returned
value, not an expected-value substitute. Reached writes and heap survive
inner errors, faults and cutoffs; only settled observations retain their
existing receipts. An inner failure skips the outer helper. A missing helper
precedes inner lookup; a nonmatching descriptor uses the original route,
not a hidden helper fallback. Protected calls, starred actuals, and other
nested call or result-binding routes are unchanged. Run
`scripts/check-python-saved-default-helper-actual.py` with the same options
for the priority, refusal and reached-state controls.

`Core.Closure.TupleEquality` certifies a read-only precursor for the next
boundary: a nonempty fresh tuple with a matching allocation witness, and a
nonallocating literal expectation, each with at most three exact integers.
Ordered comparison agrees with the existing tuple comparator on that domain
and preserves the two ordered payloads on inequality. A constant-origin or
malformed descriptor is not a fresh witness; booleans and other elements
are outside this profile even where Python would compare them. The literal
preparation preserves the heap in Ordinary and Finite, and the rule reads
only a successfully returned value from their projected reached state.

`Functions.Run.SelectedTupleEquality` provides a standalone continuation.
Ordinary and Finite take a session at the publication step, publish the
checked descriptor, and require the live inner value to be that descriptor.
Seeded takes the reached namespace and the existing saved-publication ledger.
All three accept only the selected legacy equality helper, up to three
literal integer actuals, and a fresh return of one to three local reads from
a checked saved-default row. They preserve the original inner result, then
prepare the expectation and compare on the reached heap. Successful and
unequal comparisons keep the actual tuple identity and both operands.
`SelectedTupleEquality.Transport` projects inequality to a raised
`AssertionError` instance with one tuple-pair argument: the actual returned
heap descriptor and the literal expectation, in that order. The existing
handler machine can bind it, re-raise it, or propagate it through cleanup
unchanged. This is not a general `.args` or exception-identity model. Seeded
passes the same runtime instance to handlers while preserving separate
inner-return and legacy-helper receipts. Inner errors prevent comparison.
Checked faults skip handlers, and cutoff yields the reached state for
inspection but no completion. Neither creates a settled call receipt.

Use `scripts/check-python-selected-tuple-equality.py` with the same CPython
and corpus options to stage the actual line-10 site and publication. This
standalone route completes on all three presentations with an explicitly
supplied helper.

Normal Ordinary module execution also uses the checked call at the unchanged
line 10. A successful publication retains its descriptor for an immediately
adjacent bounded discarded call to that binding. The first statement of an
immediately adjacent protected body is also eligible: entering the `try`
advances control without writing the namespace. A successful direct
comparison with no pending global writes may pass the same descriptor to
the next adjacent direct comparison. An intervening statement, protected
body exit, or unsuccessful comparison cannot pass it. Each next site checks
the live helper and inner descriptor in that order before entry. Other
shapes and descriptors take the original
nested-call path, with no helper fallback. An unequal reached return uses
the existing handler state machine; a suspended invocation consumes only
module fuel and cannot select a handler.

`Functions.Run.runPrefixFinite` executes the same module transitions with
association-list heap and code steps for the selected invocation. Other
module instructions still use the existing module semantics.

Seeded module execution uses the same adjacency check, including consecutive
direct comparisons. Its
witness is the actual successful publication binding, checked against both
the saved-only ledger and the reached lookup after overlay writes. The
historical ledger alone does not authorize the call. The scoped invocation
uses the existing Seeded callback fuel; suspension retains the reached
heap but cannot enter a handler or produce either receipt. For protected
bodies the first reached result is passed to the same handler and cleanup
routine as other protected calls. Frame-builtins mode keeps its previous
route. Run `scripts/check-python-module-tuple-equality.py` for the exact
prefixes, three-presentation state comparisons, cutoff, protected-body,
receipt, and refusal controls. With the explicit helper, all three
presentations now complete the unchanged `lambda_defaults.py` prefix
through line 12. Each `f2` return is a distinct allocated tuple; Seeded
records each inner return and helper success separately. The default
configuration still fails at the first missing helper.

An adjacent discarded exception-helper call can also consume that publication
witness, either directly after publication or after a successful write-free
direct comparison. The runner reads the live helper, exception class,
callback and flat actuals in that order. The callback must be the witnessed
saved-default tuple closure; at most four exact integer actuals are passed
unchanged to its real binder. Ordinary and Finite step this invocation with
module fuel. Seeded uses its existing bounded callback observation and issues
a helper receipt only for the completed selected invocation, retaining a
matched exception in that receipt. A wrong exception propagates unchanged;
a normal return keeps its allocations and fails with the supplied helper's
assertion. A fault, refusal, or cutoff does not count as a caught exception.

A normally completed exception helper can pass the same publication to the
next checked direct call, including another exception expectation or tuple
comparison. This requires terminal delivery of a matching Python exception,
an empty **unreplayed** write log, and the same live callback descriptor.
The next site repeats lookup and selection; unrelated statements, protected
suites, mismatches, writes (even of the same value), and unsettled calls
cannot pass the witness along.

With the original `___assertEqual` and `___assertRaises` explicitly supplied
and stock `TypeError` present, the exact `lambda_defaults.py` prefix through
line 27 completes in all three presentations. The shared saved-suffix rule
publishes `f3` at line 17 with all three default values. Its live descriptor
then handles each omission/override case on lines 19–22 and the excess
actual on line 23, which does not enter or allocate a tuple. The binder's
payload is the existing structured `positionalArity` (expected and supplied
counts), not CPython's formatted `TypeError.args` string. The [CPython 3.13.5
differential](../../../scripts/check-python-saved-default-callback.py) loads the
original helpers by hash and checks the reached values, identities and
receipts.

The checked module lambda at line 26 combines a nonempty saved integer
suffix on its fixed positional prefix with one final local `*` collector.
The linked definition rechecks the fit against the fixed slots **excluding**
the collector. The shared Ordinary/Finite binder completes `take fixedCount`
with saved values and packs only `drop fixedCount` using the existing
collector allocator; an empty overflow uses the empty tuple without a new
heap cell. Seeded admits the exact successful publication and passes bounded
integer actuals through the discard route. The separate sole-collector and
saved-only profiles are unchanged.

Lines 28–31 use the adjacent published-closure comparison route with a
fresh return display of up to three items. The display may contain one
shallow exact-integer tuple child (up to 16 items); its other items must be
exact integers. The child is either the canonical empty tuple or the
original allocated collector, whose address and contents are checked in
the reached heap. The parent gets its own allocation after the child.
Comparison checks both shapes and compares in tuple order, ignoring child
addresses only for equality; a mismatch carries both original ordered
operands in the assertion tuple pair. The closed literal expectation
reserves no heap slot. General nested displays, other helpers and
nonadjacent publications are not enabled by this route.

All three runners complete the unchanged `lambda_defaults.py` with the
original explicitly provided helpers and stock `TypeError`. Line 32 uses
the existing callback transport: the real binder raises
`positionalArity 1 0` without entering `f4` or allocating a tuple, and the
helper catches it. The default environment still fails at the first
missing `___assertEqual`.

For an adjacent `___assertEqual(f(...), (...))`, a named saved-default
publication can also take closed integer keyword inputs. The compiler
checks the positional-or-keyword declaration against the actual formal
slots; `co_varnames` introspection is not used for binding. After the live
helper and callee checks, the pure binder supplies one argument per slot,
using the saved suffix only for omitted slots. Up to three source operands
can include closed integer list/tuple `*` displays and text-keyed integer
`**` displays; at most three integer actuals result. Their intermediate
displays are not placed in the model heap. Duplicate mapping display keys,
live spreads and computed inputs are outside the source profile. Duplicate
assignments, unknown keywords, missing slots, and positional-only
signatures do not enter the callee or fabricate Python errors or receipts.
The Ordinary/Finite invocation and Seeded receipt boundary are the same as
for adjacent tuple comparisons.

With a captured frame builtins object, only this closed keyword site has a
checked adapter. It validates the actual heap dictionary and reads the
reached module globals before the captured keys. It never consults the
independent Seeded builtin table after a captured miss. A missing helper
stops before the callee lookup; a present nonmatching value is a profile
refusal. The same-run saved publication and the capture-free local tuple
return checks still apply. A valid preamble helper therefore works without
adding it to captured builtins. Positional continuations, arbitrary
callable bodies, and protected argument-error delivery are not widened.

For a named call used as another call's actual, the source checker may
expand one final `*` applied to a closed tuple of exact integer literals.
The preceding actuals must also be exact positional integer literals, and
the total after expansion is at most four. The checker retains the original
expressions in order and lowers them through the ordinary positional-actual
translation. There is no runtime spread object in this profile: evaluating
and expanding the closed tuple has no observable effect, and the tuple
itself is never passed to the callee. The live outer callee is read first;
the inner call uses the existing saved defaults, collector allocation,
arity checks and helper transport. No rule is added for a named or computed
spread, a list spread, multiple spreads, or keyword binding.

This admits and executes the unchanged `lambda_stararg.py` with both
explicit helper placements, including the final caught shortage. Without
the helpers the newly admitted file instead stops at the original missing
`___assertEqual`. The [differential](../../../scripts/check-python-lambda-tuple-spread.py)
checks all physical prefixes of both lambda fixtures and the refusal and
cutoff boundaries.

### Named saved-default returns

The original `func_defaults.py` and `func_stararg.py` are the next
reusable pair. With explicit inputs, both previously reached line 12:
Ordinary/Finite entered `f2` but equality refused its untracked tuple,
while Seeded refused before its entry. The later complete definition of
`f4` (lines 29–30) separately caused the whole-file parameter-profile
rejection. The SHA-256 pins are
`99d4c9d546ea7a6c1368a44836d1318f96b8a319c419b264f7b02d59a1277a6a`
and `f5f637bc62bda73e32de1024d34d4cff4202855cb86c8470f1bc3b1c9636184a`,
respectively.

A named saved-default definition that only returns a checked tuple of
own-local reads now uses the same fresh lowering as its lambda counterpart. The
named mixed default/collector signature is admitted only for that same
return profile. The compiler checks the original statement and parameter
layout; it does not replace the definition with a lambda. Both forms
reuse the ordered saved suffix, overflow allocator, and selected helper
transport unchanged. Other fixed saved-default bodies keep their old
lowering; mixed bodies with extra statements or nonlocal returns remain
outside the rule.

Both unchanged files complete in the three runners with the original
explicit helpers and `TypeError`, and without the helpers reach their
first missing `___assertEqual`. The [named-definition differential](../../../scripts/check-python-saved-definition-returns.py)
checks executable physical prefixes, reached effects and tuple identities,
arity errors, ordered mismatch, and cutoff without a helper receipt.

### Linked exact-integer name updates

Direct statements in a function body can now use `name += rhs` and
`name -= rhs`, where the RHS is a checked signed integer literal or live
name. The source translation proves that the target read and subsequent
store address the same slot (fast local, owned cell, or captured cell) or
the same declared global. The executor reads the old target first, then
reads the RHS, then checks both value tags with the existing exact integer
augmentation operation. The existing store commits only on success. A
failed read, out-of-profile tag, and fuel exhaustion remain distinct;
any earlier successful store remains reached. Attribute and subscript
targets, overloaded operators and updates inside control-flow suites are
outside this rule.

With the original explicit helpers, unchanged `nonlocal-function-vardef.py`,
`nonlocal-function-vardef-shadow.py`, and `nested-nonlocal.py` complete in
Ordinary, Finite and Seeded. Their prior intake stops were at the first
nonlocal update (lines 5, 5, and 4). The uncaught unbound sibling really
raises `UnboundLocalError` in CPython; the model's linked local read
preserves that error and the prior nonlocal cell updates. The two
`unboundlocal-augassign.py` pins catch this same error in Seeded with the
original exception helper and class supplied; the Ordinary/Finite helper
call still refuses. The nested arithmetic actual `f() + 0` in
`test-add-with-funcs.py` is a separate compiler boundary. None of these
changes installs helpers implicitly.

The [linked-name differential](../../../scripts/check-python-linked-name-augment.py)
checks original bytes, physical prefixes and both helper placements, plus
aliasing of shared cells, shadowing, reached updates, error priority,
refusal, and cutoff against CPython 3.13.5.

Seeded top-level unpack additionally accepts a named call with one signed
integer literal when the live descriptor is a same-run publication with
one parameter and a checked straight-line body returning two distinct
fast locals whose last stores create closures. It uses the ordinary binder
and the existing sequence unpack, preserving the two descriptors and their
captured cells. Factory effects and its receipt survive a subsequent
unpack arity error; faults and cutoffs do not produce completed-call
receipts. This is not additional flat, nested, or protected-suite call
admission. Unchanged `nonlocal-function.py` now completes in all three
runners with the original helpers in either explicit placement. With
truly empty inputs it unpacks the pair and then reaches the missing
`___assertEqual`, just as CPython does. The
[closure-pair differential](../../../scripts/check-python-closure-pair-unpack.py)
checks the exact prefixes, child identities, captured-cell updates, and
negative controls against CPython 3.13.5.

The rank-5 body conjunction checks two or three single numeric comparisons
in a message-free `assert`, in source order. Each element uses either the
existing name-versus-integer read or the checked named nullary call versus
an integer or Boolean literal. Calls through formals, nested or longer
conjunctions, `or`, general truth tests and messages are not part of this
rule. The emitter chains existing assertion continuations; only a true
comparison reaches the next operand. False delivers the empty
`AssertionError`, while a reached exception or executor fault keeps its
original failure and effects. The ordinary and finite executors are unchanged.
Check the exact prefixes and paired controls with
`scripts/check-python-body-conjunction.py` (CPython 3.13.5,
`--corpus <programs>` and `--output <json>`).

The rank-6 rule checks only `assert callee(*spread) is None` with two named
global reads and no message, mixing, or keywords. Ordinary saves the
live callee before reading `spread`, validates the exact list reference
against the reached heap, and passes up to eight current flat elements
in order to the existing invocation. Aliases see item writes; neither a
new tuple identity nor an arity or callability decision is introduced
before expansion. Only the actual `None` result succeeds; reached
exceptions and faults precede the assertion check. Non-list, non-flat,
and out-of-bound spreads remain model refusals, even where CPython
would expand an iterable or raise `TypeError` on a noniterable.

Seeded uses the same expansion and exact `None` check with a narrower
entry guard: at most three integer elements, matching the fixed arity of
the exact same-run published function. Saved suffixes, collectors, and
bodies containing nested or protected calls are excluded. Missing names
are resolved in source order before this guard. Other unsupported values
and mismatched arities are refusals, not invented Python errors. The
checked Seeded and Ordinary preparations use the same invocation on the
projected reached session. Seeded keeps its normal write readback and
issues a receipt only on a settled invocation. Thus exact prefixes 5 and
6 of `testfunctions1.py` complete in Seeded with one receipt and no extra
allocation.

Run `scripts/check-python-starred-list-assertion.py` with CPython 3.13.5,
`--corpus <programs>` and `--output <json>`.

The separate Ordinary protected discard accepts one named or exact scalar
spread and reuses the live-list preparation above. After callee and spread
lookup, an exact int, bool, or `None` spread on a resolved linked function
raises a structured pre-entry `TypeError` carrying that function and scalar.
The existing protected dispatcher looks up each reached filter in order.
The error does not guess CPython's diagnostic name from the call site:
CPython formats the live function's `__module__` and `__qualname__`, which
this profile does not model. Binding a handler target for this structured
error remains unsupported; an unbound handler or bare re-raise uses the
existing machine. Unsupported iterables, bad list witnesses, and unmodeled
scalar-spread receivers are refusals, not catchable errors.

Seeded shares only the failed scalar preparation for a resolved same-run
published fixed-signature function, not successful iterable preparation or
any linked-body entry. Saved defaults and collectors are excluded. The
structured error carries the selected function and actual scalar; no call
receipt is added. The existing handler machinery sees reached writes and
looks up the actual filter, which remains unprovisioned by default. Thus
`testfunctions1.py`'s default Seeded run retains the first receipt and
raises `NameError` at `TypeError`. With just the stock class supplied
explicitly it handles the first error (`x = 3`). No stock provisioning
changed. Run `scripts/check-python-protected-starred-discard.py` with the
same flags.

The separate protected positional bridge handles only failures of a flat
name call discarded in a try body with no active exception. At most three
literal integers or live name reads yielding exact integers are prepared
left to right by the Ordinary operand evaluator. Only an exact same-run
published function with a resolved fixed signature of one to three
parameters and a mismatched count reaches the ordinary binder. A fixed
nullary signature also reaches that binder for exactly one integer actual;
other nullary counts still use the existing adapter. Code and
capture faults remain noncatchable. No function enters, no receipt is
added, and no exception payload is invented for `except ... as target`.
Other call forms, matching arities, collectors and saved defaults keep
the existing dispatch. With explicit stock `TypeError`, Seeded now also
finishes the whole pin with `x = 4`; default Seeded still fails at the
first filter lookup. Run `scripts/check-python-protected-positional-arity.py`
with the same flags.

The protected module checker also admits one discarded explicit keyword
with a literal integer or a live global read, and only in the protected
body. Ordinary resolves the live callee before reading the argument;
only a linked exact nullary declaration can report a structured
unexpected-keyword error here. The reached namespace feeds existing
handler selection, with no body entry or invented exception payload.
Seeded shares this failure-only rule for a recorded same-run function and
an exact integer actual. Its live reads distinguish a missing name from a
present seed-only value; structural code and capture faults remain faults.
The settled overlay feeds the existing filter, preserving earlier receipts
and adding none. No default filter or broad keyword binding is supplied.

The rank-4 body rule accepts a message-free `assert f() == literal` with
one named nullary call (not through a formal parameter) and a Boolean or
integer literal. The live callee
is resolved and called once. On success only, the continuation runs the
existing stock equality assertion in the reached heap, without adding a
local slot. A callee error takes priority over comparison; an unsupported
comparison remains a fault, not an `AssertionError`. The Seeded factory
recognizer skips this continuation only for a nullary read of a private
local it already tracks as a fresh closure, with a Boolean or integer
comparison literal. The tail must independently pass the factory check.
The same-run ledger, arity, Ordinary call, and result settlement are
unchanged: reached writes and cells survive failure, and only an actual
returned function binds the destination and becomes an escaped callable.
At the top-level module assertion boundary, a flat named nullary call
on the left of equality with one Boolean or integer literal can use the
existing escaped-argument route. It still resolves the live binding,
checks the same-run escaped descriptor and arity, and runs the callee once
in Ordinary. Only a normal return reaches the shared scalar comparison;
earlier errors, faults, and reached state pass through. Protected
assertions, nonempty calls, and other comparison forms do not gain this
permission. Reproduce the unchanged `testfunctions8.py` Ordinary and
Seeded completions with
`python3.13 -IB scripts/check-python-call-comparison.py <corpus> <output>`.

At the Ordinary module boundary, `assert factory()() == <integer or Boolean>`
without a message now uses two existing calls: resolve `factory` live,
save its returned callee in a private slot, and call that value once. Only
its normal return reaches equality. Rebinding `factory` while it runs
cannot change the saved target. When the message itself is another
`name()()` chain, Ordinary runs that chain only after a false comparison
and uses the reached namespace for its lookup. Errors in either chain
win over assertion construction. On message success, one exact integer,
Boolean or `None` is stored as an argument, not as formatted text.
Text and live dictionary references reuse their existing exception
representations. Explicit `None` gives a single argument, unlike an
assertion without a message. Outside this result profile the reached
message faults instead of manufacturing an exception. CPython 3.13.5
also evaluates the message only on false (`Python/compile.c`,
`compiler_assert`) and stores its result in `.args` (`Objects/exceptions.c`,
`BaseException_init`).

Both Ordinary call phases have a finite-prefix projection. For this
message-bearing plan only, Seeded checks each reached factory against
the same-run factory ledger and uses the returned function from its
actual receipt for the immediate second call. Its Ordinary binder
checks the second call's signature. The borrowed callee is not published
or added to the persistent escape ledger. Both chains share the exact
write overlay over the original namespace; a proof relates overlay reads
to Ordinary phase settlement. The comparison and payload use the raw
executor value, not a round trip through the receipt. Seeded settles
all reached writes even on errors, faults, or fuel cutoffs, and records
only settled call receipts. Unchecked factories are still refused, and
this does not admit the separate message-free chained form in Seeded,
protected assertions, or arguments on any of the calls.
Check the exact cutoffs and failure controls with
`python3.13 -IB scripts/check-python-lazy-chain-message.py --corpus <program-root> --output <json>`.

### Integer assertion messages in linked function bodies

A standalone body assertion with a literal, name, or checked addition as
its message can use a single checked test or a flat conjunction of two
or three checked tests. These lower to an assertion action with no local
handlers. Tests execute left to right in the reached frame. The first
false test skips the remaining tests and evaluates the message exactly
once. Only an exact integer result produces `AssertionError` with that
one argument. A reached operand error passes through; an evaluated
out-of-profile message remains a fault. Existing protected text-message
assertions are unchanged.

Ordinary and Finite share the reached-state suite projection. Seeded
calls that already enter through the checked Ordinary direct-call route
retain the exact error and reached heap; this rule adds no call entry
permission or extra receipt. See `scripts/check-python-body-integer-message.py` for CPython 3.13.5
message, priority and refusal controls.

### Exact tuple subscripts in linked bodies

A named receiver can be subscripted by a signed integer literal or a
live name. Equality of that result with an integer literal uses the
existing checked comparison. The operands are read receiver first, then
index; only then does the tuple profile check the two values. It accepts
flat tuples (including empty tuples and heap-backed tuples with matching
witnesses) and exact integer keys. Neither a Boolean key nor a non-tuple
receiver uses the stock sequence fallback. They remain checked executor
faults, not Python index errors. The existing sequence evaluator handles
negative indices and distinguishes in-width out-of-range indices from
arbitrary integers outside the signed index width. The read does not
allocate or reconstruct a tuple, and does not change other subscript paths.

The same reached-state projection covers Ordinary and Finite operands.
An already authorized Seeded direct call can reach the same operation,
including after the Ordinary binder packs actual scalar `*args` in a
nested ordinary call. Direct Seeded module calls to a collector do not
gain authorization. See `scripts/check-python-linked-tuple-index.py`
for differential, projection, and refusal controls.

### Stock tuple length in linked body comparisons

An equality to an integer literal can have a named call with one
positional name on its left. The existing prepared-call evaluator reads
the callee and then the actual according to the current frame, global
write overlay and supplied namespace. Only a saved stock `len` descriptor
and a flat materialized tuple reach the stock length rule. An alias of
stock `len` works; its spelling does not grant dispatch. Present non-stock
bindings or unsupported actuals fault after both reads, while missing or
unbound names report the reached lookup error. No arbitrary callable or
`__len__` is invoked.

The previously authorized Seeded direct-call path uses the same body
and retains the reached state. This includes actual scalar `*args` after
an Ordinary nested binder packs them; it does not authorize direct Seeded
collector entry. This correspondence covers values that project through
the existing callback namespace. A present Seed-only shadow that has no
Ordinary representation is still a projection refusal, not an absent
binding or permission to use the shadowed builtin. The unchanged
`testfunctions2.py` definition prefixes now publish `b` without calling it
or allocating a tuple. See `scripts/check-python-linked-tuple-len.py`
for stock-only, lookup priority, projection and lazy-assertion controls.

### Positional call results tested against `None`

A message-free module assertion may test `name(...) is None` with zero
through three exact integer literal positionals. The call uses the existing
call path: resolve the live name, prepare actuals in order, and invoke once.
Only a successful return reaches the singleton test. A non-`None` return
produces an empty `AssertionError`; call errors, faults and reached writes
are preserved. No other identity operands or call shapes are added.

For this assertion only, Seeded can also enter a positively marked,
same-run published sole positional collector with no captures, owned
cells, closure tuple, or saved defaults. The linked body is limited to
straight-line checked reads, tuple indexing and stock tuple length,
integer addition, writes and assertions, including a handler-free lazy
integer message. The Ordinary binder packs the actual vector. The
assertion tests the actual returned value independently of its call
observation. Settled calls retain the returned value or Python exception;
faults and live prefixes keep the reached heap without a settled receipt.
This does not authorize discarded calls, arbitrary linked bodies, or other
argument profiles. At this same site, a supplied frame-builtins object
must be a live exact dictionary. Reads in the entered collector consult
reached global writes, then module globals, then that dictionary—not the
independent ambient seed. The checked body cannot mutate its dictionary;
argument packing keeps old storage, and settlement uses the same handle.
A present unprojectable entry is not a missing name. A dangling or
non-dictionary handle is refused before entry. The dictionary's existing
atom, dictionary-reference, and empty-tuple values project; other selected
entries remain unsupported, not absent.

The whole unchanged `testfunctions2.py` compiles and finishes in both
runners with only explicitly supplied stock `len`. With an empty
namespace, both enter once, pack `(5, 6)`, and raise the genuine `NameError`
for `len`; Seeded records that failed call. In the supplemental replay the
captured dictionary includes class/exec metadata but no `len`. The ambient
stock profile is not a fallback for that dictionary, so this run also
reaches a genuine missing-`len` error. See
`scripts/check-python-positional-none-assertion.py` for differential,
refusal and reached-state controls.

### Flat tuple module values

The function-aware module plan can bind a flat tuple assembled from
integer, Boolean and `None` literals and live module reads. The same
ordered tuple product is available in linked positional operands.
Ordinary and seeded execution share the closure tuple assembly rule.
Both complete the reached reads before checking that every item fits
the exact scalar profile. A failure retains the incoming target
binding and heap. Reading or aliasing a bound tuple uses the existing
module lookup and assignment rules. Rebinding an item name or a tuple
name preserves the earlier value in its aliases. A successful nonempty
display with a live item read reserves one initialized slot on the
shared closure heap. The binding carries the tuple object's address
and exact contents. The empty tuple has canonical identity without a
slot. Nonempty closed displays retain their scalar contents and leave
constant-sharing identity outside this profile. A failed assembly
preserves the old binding and allocation frontier.

The one-positional stock `tuple` rule uses the existing seeded callee
lookup and operand order. An exact tuple argument returns unchanged
through settlement, including its address when it has one. An alias
or later rebinding leaves earlier references intact. Generic tuple
identity assertions remain a separate source boundary.

### Checked calls as equality-helper arguments

The published-closure operand adapter accepts up to three exact integer
arguments after confirming the closure's same-run publication. The
current module selector uses it for admitted zero-argument published
calls. Ordinary entry checks arity and runs the body with the reached heap. Settled inner receipts precede outer helper settlement.
Flat tuple results retain their exact tags in the inner receipt. When the
live callee is the equality helper and both operands are exact flat tuples,
the helper compares lengths and corresponding items using scalar equality.
Booleans compare numerically with integers, and None matches None.
A mismatch raises AssertionError with both original tuples in order.
A defined inner stop retains
earlier receipts and skips later arguments and the outer invocation.
Faults and exhausted prefixes retain the reached heap without a settled
receipt for the interrupted inner call.

`varargs.py` still needs checked source variadic signatures. Its
first supplied-seed call has an empty positional list. When variadic
metadata is linked, ordinary entry can bind the empty tail through
this argument path using the same-run descriptor. Starred operands
inside an inner call, tuple equality, and typed callbacks have their own
prerequisites.

The local future integration control combines #3762's linked signature
with the #3823 operand adapter on the unchanged `varargs.py` pin. Under
each supplied helper placement it reaches the end of the module with
four integer-zero results alternating with four helper `None` receipts.
The final binding is the second declaration's lambda and both heaps are
empty. The 536-input comparison attributes the compiler admission to
the linked source. The local selector changes only this input's two
supplied-seed outcomes. Main still reaches the signature guard.

A linked zero-argument call through the resolved stock `tuple` descriptor
returns the canonical empty tuple. Its settled receipt carries the empty
tuple payload, and both heaps retain their incoming state. The live
module-first lookup lets a saved stock alias survive rebinding of `tuple`.
In the first statement of `tuple-constructors.py`, the inner empty
tuple receipt precedes the equality helper's successful None receipt.

### Checked positional preparation and variadic binding

The closure call layer can prepare a positional list from single values
and starred scalar tuples. It saves the selected callee first, then uses
the state reached by each operand to evaluate the next. Each tuple
contributes its items in order. Failure retains the reached caller state,
including effects of the failed read. Arity checking consumes the complete
positional list.

The variadic binder sends the fixed prefix to its declared slots and
collects overflow into an exact scalar tuple. Its distinct rest
destination can be a local or an owned cell. Core and Finite use the
existing positional frame writer. The compiler and module dispatch still
select fixed signatures. Source integration needs a variadic signature
guard and a checked starred operand adapter. Saved defaults, keyword
binding, and typed callback dispatch are separate prerequisites.

CPython accepts the list, string and range operands in
`non_tuple_starag.py`. They require other iterable value profiles,
and the full input also needs string tuple items and a tuple-aware
helper. The earlier saved-default publication refusal for the defaulted
lambda probes is recorded in the focused comparison below; a defaulted flat
discard does not support their result-binding, assertion or callback routes.
Whole execution also needs nested tuple results, tuple
equality in the helper, and `___assertRaises(TypeError, ...)` with
positional callback arguments. The checked lambda profiles described above
now cover those routes, including the final literal tuple spread in
`lambda_stararg.py`. CPython reaches a missing `TypeError` when given only
the helper names. Both lambda inputs complete with that class explicitly
supplied. The core binder controls are in
`python3 -I scripts/check-python-variadic-positional.py`.

The decorator row completes normally in CPython with no helpers. Its
closures require call results as arithmetic operands and subtraction.
The module also needs inside-out decorator application with callable
arguments, publication of the final decorated binding, and a call
result as a comparison operand.

The factory ledger authorizes exact descriptors recorded by a successful
publication or factory binding in the same run. The separate argument
selector uses the escaped ledger only after resolving the live equality
helper in a discard call. Imported descriptors, broad value-return
assignments, arbitrary call-result callees, keyword expansion, and
ordinary calls through the general seeded dispatcher require their own
admission and settlement rules.

## Corpus replay handoff

Use the same raw inputs, hashes, and historical selection as the ordinary
module-call replay. Compile each input once with
`ModuleEntry.Functions.Run.compile`. Record compilation rejection before
choosing the runner. Keep the ordinary result and the explicit seed
profile in separate ledger fields. The seeded entry reports unsupported
instructions and calls separately from Python errors. Only count a
completion/output match within the admitted seeded profile.

For the hash-pinned assertion case, run the checked stream with
`Namespace.empty`, `Seeded.legacySeed .builtin`, and
`Seeded.legacySeed .preamble` independently. The two legacy seeds each
provide the `AssertionError` class. The builtin seed installs the two
helpers in the builtin table and the preamble seed installs them in the
module. The preamble seed is a projection onto the bindings used by this
call. The original CPython runner executes the full preamble separately.
Compare the completion, output, and specified residual user bindings
under each profile.

The upstream raw case at revision
`b7ff99372dd24845cf84e58c96b877f15764b276` has SHA-256
`822abc163f457af8784c41c08cef152ecbb1266bb9704197292944386bc3dd79`.
The legacy SOS report records successful completion with empty output
and 21846 transitions. A compatibility rerun of the upstream runner on
CPython 3.9.25 with typed-ast 1.5.5 recorded successful completion with
empty output and 22146 transitions. The recorded transition totals are
separate from the observable completion and output comparison. The
seeded Lean runner's typed call receipts represent module call outcomes.
[Public case](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/lambda-py/python-reference/exceptions/assertion-error.py)
· [Archived SOS result](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/reports/sospython.json#L3931)
· [Legacy CPython invocation](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/evaluation/run_cpython.py#L50)

The three nested-call cases from the same audit set match CPython under
each equivalent restricted namespace. All raise `NameError` with no
changes to user bindings.

| Pinned case | First missing name in empty namespace | First missing name in either supplied seed |
| --- | --- | --- |
| `bool-callable.py` | `___assertIs` | `___assertIs` |
| `bool-int.py` | `___assertEqual` | `int` |
| `bool-isinstance.py` | `___assertIs` | `___assertIs` |

The full preamble supplies `___assertIs` and `___assertIsNot` and runs with
stock builtins. The table uses the exception-helper projection
`legacySeed`. The separate opt-in `legacyBoolIntSeed` adds the typed
`int(bool)` builtin and the mixed integer/Boolean `___assertIsNot`
helper. The builtin uses builtin fallback in both placements, and the
helper uses the selected harness namespace.

In both Boolean-integer placements, `bool-int.py` completes normally
in Lean and CPython with no changes to user bindings. Lean records eight
calls in order, including the exact integer conversion results and
`None` from each assertion helper. The other two rows still raise
`NameError` for `___assertIs` in those projected namespaces.

`legacyBoolCallableSeed` independently extends `legacySeed` with
`___assertIs` in the selected harness namespace and stock `callable`
and `len` in builtin fallback. `bool-callable.py` completes normally
in both placements with no changes to user bindings. Its four receipts
carry `True`, `None`, `False`, and `None` in order. In this projection,
`bool-int.py` reaches the missing `int` and `bool-isinstance.py`
reaches the missing `isinstance`. The separate CPython full-preamble
run with stock builtins completes `bool-callable.py` quietly.

`legacyBoolIsinstanceSeed` independently extends `legacySeed` with
`___assertIs` in the selected harness namespace and stock `isinstance`,
`bool` and `int` in builtin fallback. The pinned `bool-isinstance.py`
completes in both placements with an empty user-binding delta. Its six
instance checks return `True` four times, then `False` twice. Each
paired identity assertion returns `None`. In this projection the
`bool-callable.py` control reaches the missing `callable` and
`bool-int.py` reaches the missing `___assertIsNot`. The full pinned
preamble on stock CPython 3.13.5 completes the instance case quietly.
[Pinned Boolean cases](https://github.com/koehlma/rigorous/tree/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/lambda-py/python-reference/bool)

The two pinned scalar equality rows now complete normally in the ordinary
runner and every restricted seeded namespace. `testassign1.py` retains
`x = 5`. `testintegers1.py` leaves user bindings empty and reaches its
final negated assertion. Both have empty call traces. The replay checks
these rows and the other seven admitted inputs against CPython, with the
namespace and outcome recorded for each profile.
[Pinned equality rows](https://github.com/koehlma/rigorous/tree/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/k-python/programs)

The pinned `assert-silent.py` case publishes `failing_function` under
all three restricted profiles. The empty profile then raises
`NameError("___assertRaises")` during callee lookup. In both supplied
profiles, the runner and CPython execute the callback and catch its
empty assertion error. The helper returns `None`, and the function
binding survives in every profile.
[Pinned publication row](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/lambda-py/python-reference/exceptions/assert-silent.py)

The pinned `testscope3.py` row completes in the empty, builtin and
preamble-global profiles, in agreement with CPython 3.13.5. The same
published function remains bound. Lean retains cell 0 with integer value
5 and emits one direct-call receipt with result `None` and an empty
caught field. The internal ordinary calls use the shared executor.
[Pinned direct discard row](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/k-python/programs/testscope3.py)

```sh
make check CHECK_TARGETS='+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms +Silmaril.Languages.Python.Core.Module.SeededCall.Observation.Thms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/module-seeded-call/Publication.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/module-seeded-call/Callback.lean
python3 -I tests/languages/python/source-module-entry/check_seeded_run.py
python3 -I tests/languages/python/source-module-entry/check_seeded_run.py --upstream /path/to/pinned/rigorous
```

The independently authored fixtures exercise the empty control, both
seed placements, shadowing, caught and unmatched assertions, and
the two missing-exception diagnostics. Nested-call fixtures check
callee and argument error precedence, receipt order, assertion delivery,
and residual bindings. Unsupported fixtures run only in Lean. The
optional upstream check validates the revision and raw-file hashes
before emitting the same inputs under the empty, legacy and opt-in projections.
[Fixtures](../../../tests/languages/python/source-module-entry/check_seeded_run.py)


## Fixed and supplemental legacy replay

Use a clean checkout of the public corpus revision
`b7ff99372dd24845cf84e58c96b877f15764b276` and CPython 3.13.5. The replay
reads the shared 536 paths from the two archived result sets. Its JSON
records the engine revision and each intake, compiler or execution outcome.
The optional manifest records the SHA-256 of each input in path order.
[Corpus revision](https://github.com/koehlma/rigorous/tree/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python)

```sh
lake build --wfail +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms
python3.13 -I scripts/replay-python-legacy.py . /path/to/pinned/rigorous /tmp/python-fixed.json --manifest /tmp/python-pins.sha256
python3.13 -I scripts/replay-python-legacy.py . /path/to/pinned/rigorous /tmp/python-supplemental.json --profile supplemental
```

The fixed invocation records ordinary, empty-seeded, legacy builtins, and
legacy preamble results with their reached observations. The supplemental
invocation records four completion columns of its own. Its first pair
extends the corresponding legacy seeds with the listed represented stock
builtins, exception classes, class builder, and module name. Its second
pair adds the represented test helpers with the chosen placement. A
binding represents the relevant callable or class in Lean. The
supplemental replay uses `Seeded.stockSliceSeed` for the exact stock
`slice` class; this adds only a builtin fallback and does not model
construction. The fixed seeds do not opt into it. An invocation can
still reach a boundary of that callable's checked operand profile.

The supplemental replay supplies a module namespace and a separate captured
frame-builtins dictionary. For a checked prepared class statement, the
header and prepared class body retain their module lookup. The actual
`__prepare__`, `__new__`, and `__init__` invocations use live module globals
and the captured dictionary, not the module's stock builtin projection.
A hook lookup fault retains prior effects and prevents later phases and
class publication. For example, on `testclasses3.py` the reached `__new__`
writes `b = 2` to the prepared namespace and then misses `type` in its
captured frame. The earlier module-level `class M2(type)` is unaffected.

The command reports checked execution of the pinned sources. The separate
CPython differential scripts report parity for their targeted cases.
