# Virtual address words

[Defs][defs] models three sets of 64-bit words independently of page
translation. Open `Silmaril.Machine.VirtualAddress`. The only data field
of `Address w p e` is `raw : UInt64`. The indices select a width, a part
(`.both`, `.low` or `.high`) and an endpoint policy (`.full` or `.interior`).
The remaining fields `inRange` and `allowed` are proofs.

## Canonicality

For width *n* the low half is [0, 2ⁿ⁻¹) and the high half is
[2⁶⁴ − 2ⁿ⁻¹, 2⁶⁴). [Theorem][thms] `canonical_iff_signExtend` proves
membership in their union exactly when truncation to *n* bits followed by
`BitVec.signExtend 64` reproduces the input. Bits above bit 47 or 56 must
repeat that bit. The halves meet without a hole at width 64.

| Width | Both halves | Low, through (inclusive) | High, from (inclusive) |
| --- | --- | --- | --- |
| 48 | `Virt48` | `Low48` · `00007fffffffffff` | `High48` · `ffff800000000000` |
| 57 | `Virt57` | `Low57` · `00ffffffffffffff` | `High57` · `ff00000000000000` |
| 64 | `Virt64` | `Low64` · `7fffffffffffffff` | `High64` · `8000000000000000` |

Append `Interior` to any name in the table to exclude raw zero and
`ffffffffffffffff` (the word −1). By `low_interior_iff` and
`high_interior_iff`, only zero is lost in the low half and only all ones
in the high half. Other negative sign extensions remain eligible.

## Construction and decomposition

- `Virt64.ofUInt64` and `.raw` are mutual inverses. Every address casts
  to its raw word. `Address.ofUInt64?` checks all three indices inferred
  from the result type. The `Virt48`, `Virt57` and `Virt64` namespaces
  also expose `ofUInt64?`. The check never changes bits.
- `Address.ofUInt64?_eq_some_iff` characterizes success with a particular
  address by exact raw equality. For full words `Address.canonical_isSome`
  and `Address.canonical_eq_none_iff` characterize acceptance and rejection.
- `Virt48.toVirt57` and `Virt57.toVirt64` also work as coercions.
  `Address.to57`, `to64` and `widen` retain the part and endpoint policy.
  `toFull` forgets the interior restriction. All retain `.raw`, so checking
  the widened word at its original type recovers the original address.
- `Address.split` and `join` are inverse functions between both halves
  and the disjoint sum of low and high at the same width and policy.
  They preserve the word and commute with widening and `toFull`.
  Comparisons use unsigned raw order, with every low word below every
  high word (`join_low_lt_high`).

## Opt-in complete lattices

Import `Silmaril.Machine.VirtualAddress.Order.Thms` for Mathlib's
`CompleteLinearOrder` and hence `CompleteLattice` on **all 18** types.
The core `Defs` and `Thms` above have no Mathlib dependency.

[Order.Defs][order] lifts the linear order along the injection into
unsigned naturals and obtains finiteness by injection into `Fin (2^64)`.
`Address.halvesEquiv` bundles the two inverse functions.
[Order.Thms][laws] supplies `halvesOrderIso` for the **lexicographic**
sum, which orders the low tag before the high tag. The ordinary sum
equivalence alone does not impose a comparison across tags.

The [bounds proof][proof] places every member between two explicit
members. Mathlib's `Fintype.toCompleteLinearOrder` then supplies the
least-upper-bound and greatest-lower-bound laws for every set.
Binary join and meet compute unsigned maximum and minimum. These and
the endpoints are executable. Arbitrary set operations are
noncomputable. No enumeration of the address space is needed to
compare two addresses.

Let *H* = 2ⁿ⁻¹ and *M* = 2⁶⁴. Entries are raw unsigned values.

| Chain | Bottom = supremum of ∅ | Top = infimum of ∅ |
| --- | --- | --- |
| Both | 0 | *M* − 1 |
| Both, interior | 1 | *M* − 2 |
| Low | 0 | *H* − 1 |
| Low, interior | 1 | *H* − 1 |
| High | *M* − *H* | *M* − 1 |
| High, interior | *M* − *H* | *M* − 2 |

### Which operations commute with inclusion?

`Address.embedding` turns a word-preserving map into an order embedding.
Every order embedding between these chains preserves binary joins and
meets (`map_sup`, `map_inf`) and those of nonempty sets
(`map_sSup_nonempty`, `map_sInf_nonempty`). A nonempty set attains
its maximum and minimum since the chain is finite.

- Widening a chain with both halves keeps its bounds for either policy.
  `widen_sSup` and `widen_sInf` therefore cover empty sets too. Widening
  just one half to a strictly larger width raises the low maximum or lowers the high minimum.
- `interiorEmbedding` includes an interior chain into its full chain.
  For both halves together, neither bound is preserved. For low alone
  only the top is preserved, and for high alone only the bottom
  (`toFull_top_iff`, `toFull_bot_iff`).
- For an arbitrary embedding, `map_sSup` requires preservation of bottom
  and `map_sInf` requires preservation of top. The empty set witnesses
  failure when the corresponding bound changes.

## Scope and checks

Canonicality here is a word predicate. The model supplies no selected CPU
mode, address tagging rules, mapping, translation, permissions, provenance,
fault semantics or kernel policy. It makes no hardware conformance claim.
There is no dependency on an ISA consumer, memory implementation or codec.

Run the [word][examples] and [lattice][checks] kernel examples and replay each dependency closure.

```sh
lake build --wfail +Silmaril.Machine.VirtualAddress.Examples
lake env leanchecker --fresh Silmaril.Machine.VirtualAddress.Examples
lake build --wfail +Silmaril.Machine.VirtualAddress.Order.Examples
lake env leanchecker --fresh Silmaril.Machine.VirtualAddress.Order.Examples
```

[defs]: ../../../../Silmaril/Machine/VirtualAddress/Defs.lean
[thms]: ../../../../Silmaril/Machine/VirtualAddress/Thms.lean
[examples]: ../../../../Silmaril/Machine/VirtualAddress/Examples.lean
[order]: ../../../../Silmaril/Machine/VirtualAddress/Order/Defs.lean
[laws]: ../../../../Silmaril/Machine/VirtualAddress/Order/Thms.lean
[proof]: ../../../../Silmaril/Proofs/Machine/VirtualAddress/Order/Basic.lean
[checks]: ../../../../Silmaril/Machine/VirtualAddress/Order/Examples.lean
