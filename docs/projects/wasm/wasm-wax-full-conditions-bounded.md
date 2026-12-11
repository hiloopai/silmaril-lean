# Wax bounded condition search

`Silmaril.Wasm.Wax.Full.Conditions.Bounded` provides an exact fallback for
configuration products that exceed the exhaustive enumeration budget.

The search assigns variables from the highest mixed-radix position to the lowest
one. This makes each partial assignment a contiguous suffix of the existing
`decode` order. A three-valued evaluator tracks known and unknown guard results.
When every guard result is known, the search records the suffix's first
configuration and skips the rest. The result keeps one representative for every
distinct outcome vector, in the same earliest order as `configurations`.

The dispatcher `boundedConfigurations` retains `configurations` for products at
or below the budget. Larger products use the pruned search. The outcome cap and
search budget return the existing `Conditions.Exit` errors, so a hard case cannot
be reported as successful coverage.

Duplicate variable names use the existing enumerator. Its lookup semantics can
shadow an earlier binding, which is outside the unique-name assumption needed by
the pruning traversal.

`Conditions.PrunedGuarantees` proves the exact sequence theorem for this model.
`greedyFrom_flatten_blocks` shows that, for `BlocksConstant` blocks, greedy
search over the flattened list returns the same full `(seen, accepted)` pair as
search over the block heads. `FixedSound` remains the outcome contract for a
later evaluator instantiation, where a block whose outcomes are fixed has one
outcome for every completion.

The exhaustive product budget, pruned search work, and distinct-outcome cap are
separate from this theorem. The module makes no claim about the production
visitor or its budget accounting, and it does not define or totalize
`evalPartial`. `nonempty_blocks_le_flatten_length` remains a standalone
list-length fact.
