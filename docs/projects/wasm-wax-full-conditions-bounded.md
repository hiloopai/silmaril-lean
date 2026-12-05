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

The next integration step belongs to owner task `b06e2003`. Its Pipeline change
should replace the direct `Conditions.configurations` call with
`Conditions.boundedConfigurations`, while retaining the current diagnostic
mapping. The owner plan can continue to consume the returned representatives
because satisfiability and outcome-vector deduplication remain exact. The
representative order is preserved for isolated per-configuration lowering.

`Conditions.PrunedGuarantees` is a separate composition contract. Its
`FixedSound` assumption says that a block whose outcomes are fixed has one
outcome for every completion. The first substantive increment proves that the
greedy representative list for a nonempty outcome-constant block is its actual
first configuration object. This is the first block-level increment toward the
exact list theorem over flattened contiguous blocks. `nonempty_blocks_le_flatten_length`
is only a list-length fact. It is not a claim about the visitor's search budget.

The exhaustive product budget, pruned search work, and distinct-outcome cap are
left unconnected to this model until the visitor is given a structural total
specification. The future composition will connect ordered mixed-radix blocks,
`decode`, `fillFirst`, and the evaluator assumptions from #8261. This module does
not define or totalize `evalPartial`.
