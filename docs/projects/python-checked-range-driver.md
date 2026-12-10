# Checked source-level generator invocation and next

This continues [checked definition/entry reachability](python-checked-range-source.md)
(#9860). Inspection, independently confirmed read-only by Python entry ownership,
found **no source-driver cut in the checked seeded API** for this unchanged driver:

```python
def gen():
    for i in range(1):
        yield i

it = gen()
x = next(it)
```

The bound is a numeric literal, parameterized by a natural number in the proved
AST family; it is not a free global variable named `STOP`. The calls are separate
module-level statements, not statements inside the loop suite. Actual files for
bounds 1 and 0 are in `tests/languages/python/checked-range-driver/`.

## Exact checked route

`Driver.source` is the real Source.Module family. `compiled_exists` proves for
**every natural stop** that the actual `Functions.Run.compile` succeeds with
exactly publication, nullary `gen` invocation into `it`, and `next(it)` into `x`.
No checker/compile-success/reachability hypothesis is supplied. `expected` in the
instruction conclusion is a specification of code actually produced by checking
and compilation, not a hand-built program presented as source.

The compiled source is executed by **`Functions.Run.Seeded.run`**, which takes
`Compiled source` and runs its actual instructions with its actual code table.
This is not a theorem about the alternative `Run.advance` state machine or its
default session. The seeded API is already implemented and publicly available;
it is not a newly introduced test interpreter. `Driver.observe` observes that
compile/run pair, returning none on compile failure, never manufacturing code.

`stockSpace` supplies exactly the stock `range` and stock iterator `next` through
builtin fallback. Initial module globals are empty: **no `gen`, `it`, `x`, callback,
function reference or result is preseeded**. Initial heap/list store are empty.
The runner uses its existing default callback fuel 1000, and actual generator
resume uses its existing internal 128-step scheduler. No new or guessed fuel
bound or altered runtime is introduced; the complete execution equalities use
those actual defaults. An all-stop lifecycle/scheduler theorem was the fallback
if source driving was absent; it is not claimed or substituted here.

## Reached state and observations

- `source_prefix_creates` proves the actual first two compiled source instructions
  execute for every natural bound. Their complete observation is `created stop`:
  the exact generator-function and `it` bindings, one successful `gen` call event,
  frontier 1 and the saved checked initial frame in returned handle 0. Range
  allocation has not happened yet.
- `reached_initialization` connects that source-prefix heap/frame to the existing
  guarded RangeInit positive SOS. Its global lookup is the actual seeded
  `generatorGlobals` projection of the reached namespace and heap, parameterized
  by the compiled table, not a lookup that pretends every name is `range`.
- `source_yields` / `observe_one` prove actual **whole-source execution** for stop
  1. The complete `yielded` observation includes x=0, unchanged live handle 0,
  exact saved yielded frame, two successful call events, range-value at 1,
  iterator at 2 advanced to `(1,1,1)`, and frontier 3. The heap is exactly #9860's
  `yieldedHeap 1`, not merely a projection or isomorphism.
- `source_exhausts` / `observe_empty` prove actual whole-source execution for stop
  0: `next` delivers uncaught runtime StopIteration, x remains absent, both call
  events are retained with the second reporting that exception, and handle 0 is
  closed in exactly `closedHeap (rangeHeap 0)`. Both allocated range cells and
  frontier 3 remain; there is no rollback.

Thus source-level creation and first resume are no longer external caller
operations in this API. Existing guarded initialization/pull/exhaustion results
and the earlier 0/1 native-resume controls are preserved unchanged.

## Coordinated nonsemantic proof interfaces

Two additions were proposed and approved before shared edits:

1. `Source/Scope/Defs.lean`: explicit driver scope/result lemma, reusing
   `rangeYieldScope.children`. It proves actual analyzer success at definition
   site by reflexivity without exposing private analyzer implementations.
2. `Functions/ModuleClass/Defs.lean`: `use_assignTargets_callWith`, a general
   statement-shape equation saying a named call other than `type` cannot be a
   module-class use. The callee restriction matters: stock type construction has
   a separate meaning. This equation lives beside the existing `use_if`, and
   avoids exposing private stock-type recognizers merely to reject that branch
   of actual checking.

No existing definitions, checking profiles, admissions, runtime behavior,
Functions/Run or Seeded files, or default/root imports changed. Longer new proofs
live in same-topic proof modules. The compile proof normalizes actual exposed
functions and rewrites these proved boundary equations; it does not use native
proof evaluation. Both shared diffs require downstream CI coverage, not just
building the new leaf module.

## Reproduction and limits

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Examples
LAKE=lake python3 -I tests/languages/python/checked-range-driver/check_emission.py
# Preserve previous source-intake controls too:
LAKE=lake python3 -I tests/languages/python/checked-range/check_emission.py
```

The new check runs the unchanged CPython-based emitter on both real source
files, then kernel-checks that the emitted ASTs equal the proved instances. It
proves equality of these artifacts, **not general text-parser correctness**.
The check is independently run; it is not claimed as a registered CI test.
The leaf Examples module prints allowed-axiom audits and concrete residual-state
controls; the external consumer independently checks installed public headers.

All natural bounds compile and reach the source prefix; **complete source runs
are proved for 0 and 1 only**. No arbitrary repeated-next source family,
ordered all-stop enumeration/lifecycle, generic effects, arbitrary global
rebinding, caller profiles, ordinary Run.advance parity or full legacy parity
is claimed. No full local make check/broad replay is implied by a focused build.
