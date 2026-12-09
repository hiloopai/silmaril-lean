# Guarded stock range initialization / allocation SOS bridge

This opt-in C1 increment uses the actual generator range-acquisition route. It
allocates **two cells**, not one: a stock range-value cursor at the old frontier,
then a range-iterator cursor at the next frontier. The reply contains the latter
identity. It makes no arbitrary host-effect or generic Preparation claim.

## Public contract

`Machine.RangeInit.Step` requires an idle generator with a reached `eachRange`
clause, successful **actual** `Executor.prepareGeneratorRange`, and two explicit
`Heap.allocate` witnesses. It retains exact intermediate/reached heaps, allocated
identities, incoming cursor reply and residual frame. Initialization consumes
the clause, retains its outer suffix/locals/resume slot, and installs a waiting
loop whose iterator is the newly allocated iterator identity.

The independent positive rules separate preparation and the two allocation
facts. `step_iff_derivation` proves both directions for arbitrary exact source,
reply and target judgments. The preparation guard includes real global lookup,
operand reads, stock-range recognition, integer/arity and zero-stride checks;
those internals are not replaced by unconditional allocation rules.

`perform_iff` proves both directions between actual
`performGenerator Preparation.ordinary` success and a prepared range, exact
returned identity and exact two-allocation heap. `machine_iff` connects this
performer result to the machine relation under the idle/reached-clause premises.
`run_initialized` connects the real acquisition reply continuation to recursive
execution at the exact initialized heap/frame. `preparation_failure` proves a
failed guard remains a runner `.failed` with the original heap (no allocation).

## Exact delta and first-step composition

The optional `RangeInit.Composition.Thms` imports the public #9805 live-pull and
#9781 exhaustion headers. `heap_delta` proves:

- iterator identity = old frontier + 1; reached frontier = old frontier + 2;
- range-value and iterator payloads are installed at the two exact new cells;
- every previously allocated cell's contents are unchanged;
- global writes and keyword-owner metadata are unchanged.

The exact target heap is the actual two-allocation heap, including its reserve
behavior outside the old allocated prefix. `recognized` proves the resulting
iterator is recognized by the real cursor lookup. `first_pull` constructs the
existing live-pull judgment with explicit advance, actual heap-write and partial
frame-write witnesses. `first_exhaustion` constructs the existing exhaustion
judgment when that cursor cannot advance. Their existing public iff theorems
then yield positive derivations; no duplicated alternative pull semantics.

## Kernel acceptance

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.RangeInit.Examples
```

Examples start from an idle `eachRange` frame, not an assumed already-suspended
loop. They allocate range and iterator at identities 1 and 2, reach frontier 3,
preserve an old cell/global writes, and compose with the first live/exhaustion
positive judgments. Actual runner reduction covers allocation → pull → body
yield, and allocation → empty exhaustion → outer suffix yield. Missing `range`
produces runner failure on the unchanged heap. All use kernel checking, never
native evaluation.

## Limits

Ordinary stock range acquisition only. No generic Preparation/effect refinement,
compiler/source reachability theorem, general allocator/GC model, fair global
solver or full legacy SOS/dispatch parity. Initial frames are explicitly
constructed and preparation success is an explicit hypothesis in general laws.
No shared runtime/admission code or executable import is modified; proofs live
in same-topic proof modules. Full local `make check`/broad replay is not implied.

References: existing `Core/Closure/Executor/Defs.lean` (`prepareGeneratorRange`,
`performGenerator`), `Core/Closure/Generator/Defs.lean` (`decide`, `run`),
`Core/Closure/Defs.lean` (`Heap.allocate`, `reserve`), and the
[Python range type](https://docs.python.org/3/library/stdtypes.html#range).
