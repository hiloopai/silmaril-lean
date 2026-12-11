# Checked range-generator source to entry and resume

This C1 increment removes the earlier assumption of an arbitrarily constructed
suspended generator frame for a small real source family:

```python
def gen():
    for i in range(STOP):
        yield i
```

## What is proved

`Symbolic.CheckedRange.source stop` is a `Source.Module` AST, not a generator
machine program. The actual checker computes scopes, validates the generator
profile and produces `defineGenerator`; the actual entry compiler produces
exactly one `publishGenerator` instruction. `checked_exists` and
`compiled_exists` prove success for **every natural stop**, without assuming
checking, lowering or reachability. `expected` is the specification of the code
observed in those results, never a substitute source input or error fallback.
`entry_publishes` proves the actual entry step publishes that exact definition.

`bound_eq`, `create_entry` and `invoke_entry` prove actual nullary binding and
native generator-function invocation allocate the returned handle at address 0
and save the checked initial frame. They do not assume a suspended frame.
`initialization` / `initialization_derives` connect this reached frame to #9826's
two-allocation rule and positive SOS derivation for every stop. The range-value
and iterator cells are allocated at 1 and 2, reaching frontier 3.

For the concrete checked instances 1 and 0:

- `first_pull` and `first_exhaustion` instantiate the existing #9805/#9781
  judgments from those reached initialization states;
- `first_yield` proves actual `advanceIteratorWith` resumes the newly created
  handle, performs allocation/pull and body yield, returns integer 0, and saves
  the exact residual frame in the actual heap;
- `second_exhaustion` resumes that saved frame, returns actual `stopGenerator`
  and closes the handle in the exact reached heap;
- `empty_exhaustion` proves the empty instance allocates its range/iterator,
  exhausts without yielding and closes its handle, with an exact heap.

The heap specifications include the actual generator-handle cell, range-value
cell, cursor cell and frontier. The range/pull/exhaustion relations remain the
existing public headers, not new duplicate semantics.

## Narrow coordinated analyzer interface

The source analyzer's public `collectLexical` and `inferLexical` call private
collection/resolution implementations whose bodies are intentionally not
imported. Runtime evaluation can cross this boundary, but downstream kernel
reduction cannot. Existing public scope theorems only preserved lexical
structure conditionally on analysis success.

After coordination, `Source/Scope/Defs.lean` adds the explicit `rangeYieldScope`
result and a short, kernel-reflexive `analyze_rangeYield` theorem at the analyzer
definition site. This proves actual analysis for the source family without
exposing private implementation bodies or altering any checking function.
There are no runtime, admission, validation, compiler algorithm or root-import
changes. All longer new proofs live in same-topic proof modules. The shared
addition broadens potential CI scope to downstream scope users; scoped CI is
not a claim that every repository target was built.

## Source artifacts and checks

`tests/languages/python/checked-range/{one,empty}.py` are unchanged Python source
artifacts for the two execution instances. `check_emission.py` runs the existing
CPython-based `tools/python-source/source_ast.py`, then kernel-checks that each
emitted AST equals the corresponding proved `source` instance. This is an exact
artifact/intake check, not a general parser-correctness theorem.

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.CheckedRange.Examples
LAKE=lake python3 -I tests/languages/python/checked-range/check_emission.py
```

No native evaluator is used for proofs. The independent consumer audits the
actual compiled-source, entry-publication, creation, SOS and observable resume
lemmas for allowed axioms.

## Exact remaining limits

The source family **defines** the generator; it does not contain top-level call
or `next` expressions. Publication is an actual compiled entry step, while
nullary invocation and stock resumes are explicit caller operations on that
published definition. The runtime environment is explicitly the stock `range`
lookup (no intervening rebinding). This does not prove module call-site or
caller-expression lowering, arbitrary global environments, all stop-value
execution traces, text-parser correctness, compiler-wide source reachability,
generic effects or full legacy parity. Only compile/initialization is
parameterized over all natural stops; complete observable traces are 0 and 1.
No desired reachability or compile-success proposition is introduced as a
hypothesis. Full local `make check` and broad replay are not implied.

References: existing generator checker, Functions checker/entry compiler and
Core closure executor; [Python yield expressions](https://docs.python.org/3/reference/expressions.html#yield-expressions).
