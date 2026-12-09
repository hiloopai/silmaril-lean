# Actual generator range-exhaustion SOS slice

This opt-in slice broadens the response coverage after #9741/#9760. It does not
add another encoding increment. The machine uses the actual closure `Heap` and
`Generator.Frame`, rather than the earlier finite lookup-service presentation.

## Contract

A suspended loop waiting for a pull consumes the exact incoming `.exhausted`
reply if `Iterator.rangeCursor? heap .iterator address` recognizes a cursor and
that cursor's `advance` is `none`. These are separate premises: missing cells,
wrong kinds, and live cursors are not exhaustion. The result retains the entire
heap and clears only the active loop. Outer pending clauses, locals and the
resume slot are preserved. No target-slot write or allocation occurs.

`Symbolic.Exhaustion.Thms` imports only the machine definitions and generic SOS
foundation. Its independent positive rules have separate cursor-recognition
and exhaustion facts, with both as premises of the step rule.
`step_iff_derivation` proves both directions for arbitrary incoming replies and
exact source/target memory. `invalid_not_step` and `live_not_step` reject the
two distinct cursor controls. `actual_continuation` connects the rule to the
existing generator decision's real pull continuation.

The heavier, optional `Symbolic.Exhaustion.Runtime.Thms` imports the existing
executor definitions. `perform_iff` proves that the *actual*
`Executor.performGenerator` returns `.ok .exhausted heap` iff the projected
heap recognizes an exhausted range cursor. `machine_iff` connects that result
to the machine judgment under explicit waiting/suspension hypotheses. No laws
about `Preparation.write` or `allocate` are needed because this real branch
calls neither. This is not an assumption that arbitrary host effects are
stateless lookup. Other performer branches may update the reached heap.

`external_failure` proves directly from `Generator.run` that a performer error
remains `.failed` with its actual reached heap, rather than being relabeled an
exhaustion reply. It allows arbitrary stateful performers and error types.

## Kernel acceptance checks

```sh
lake build --wfail +Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Examples
```

The exhausted example keeps an actual heap/global write, an undefined target
slot 99, a resume slot, and an outer `whileSuffix`. The existing runner consumes
the exhaustion reply, finishes the outer suffix, retests its guard, then yields
the retained outer value. The nested-resumption theorem is kernel reflexivity,
not native evaluation. It concerns the explicitly constructed suspended frame;
it does not prove that this frame is reachable from compiler/admission output. Controls reject invalid and live cursors, show that the
slot write would fail even though exhaustion succeeds without writing it, and
show the actual invalid-cursor performer error remains a runner failure.

No existing runtime or executable import is modified. All longer proofs are in
same-topic proof modules. Public headers are opt-in. This is a single stock
range-exhaustion slice, not general generator/dispatch correspondence, arbitrary
service effect parity, iterator allocation or value-pull update coverage.

## References

- [Python for statement](https://docs.python.org/3/reference/compound_stmts.html#the-for-statement)
- [Python generator iterator methods](https://docs.python.org/3/reference/expressions.html#generator-iterator-methods)
- Existing implementation: `Core/Closure/Generator/Defs.lean` (`decide`, `run`)
  and `Core/Closure/Executor/Defs.lean` (`performGenerator`).
