# N-ary payload storage: normal-form and quotient interface

Companion to [#6718](https://github.com/hiloopai/silmaril-lean/pull/6718) (`NTree`/`NTokens`/`NBytes`) and
[#6684](https://github.com/hiloopai/silmaril-lean/pull/6684) (`NShape`).

## Motivation

`NBytes` and `NTokens` are n-ary trees that cache routing offsets.  The same byte (or
token) sequence can be represented by many structurally distinct trees—different leaf
chunking, different branching depths, different arity.  Two operations matter:

| Question | Mechanism |
|----------|-----------|
| Do two trees hold **exactly the same bytes/tokens**? | `≈` (denotational equality) |
| Do two **shapes** have the same branching structure? | `=` (structural equality, `DecidableEq NShape`) |

These are deliberately kept separate.

## Shape vs. payload equality

`NShape` (PR #6684) carries no payload annotation and represents the *structure* of a
tree.  Its `DecidableEq` instance is structural: two shapes are equal iff their `childList`
trees are recursively equal.  `NShape.extent` counts the number of leaves; a shape of
extent `k` owns a contiguous window of `k` byte/token positions.

`NBytes` and `NTokens` annotate leaves with payloads.  Structural equality on them (`=`)
would require the same branching depth, same leaf boundaries, and the same packed values
in each leaf.  Denotational equality (`≈`) only asks whether the flattened sequences
agree.

**Example — same bytes, different chunk partitions:**

```lean
-- Three-byte leaf: (3, 0xABCDEF) → toList = [0xEF, 0xCD, 0xAB]
let packed : NBytes := NTree.leaf (NBytes.rawPayload 3 0xABCDEF)

-- Two single-byte leaves split at a different boundary
let split1 : NBytes := NTree.branch [leaf (NBytes.rawPayload 1 0xEF), leaf (NBytes.rawPayload 2 0xABCD)] [1, 2] 3

-- packed ≈ split1 (same bytes), but packed ≠ split1 (different structure)
```

## Setoid instances

| Type | Module | `a ≈ b` iff |
|------|--------|------------|
| `NBytes` | `Silmaril.Prelude.NBytes.Equiv.Defs` | `a.toList = b.toList` |
| `NTokens τ` | `Silmaril.Prelude.NTokens.Equiv.Defs` | `a.toList = b.toList` |

Both are defined for **all** trees, including those with wrong cache (`wf = false`).
Well-formedness is only needed for `get?_spec` and `toList_length`.

## Normal forms

### `NBytes.normalize`

`NBytes.normalize t` is the canonical flat representative: a width-`k` branch of
single-byte leaves, where `k = (toList t).length` and each leaf is `NBytes.rawPayload 1 b` for the
corresponding byte.

Properties (`Silmaril.Prelude.NBytes.Equiv.Thms`):

| Property | Statement |
|----------|-----------|
| Preservation | `(normalize t).toList = t.toList` |
| Well-formedness | `(normalize t).wf = true` |
| Idempotence | `normalize (normalize t) = normalize t` |
| Characterization | `normalize a = normalize b ↔ a ≈ b` |

The preservation proof uses the fact that every element of `toList t` is in `[0, 255]`
(`Silmaril.Proofs.Prelude.NBytes.Equiv.toList_lt`), so applying `% 256` is a no-op.
This lemma is proved by mutual induction on `NTree` and its `List (NTree α)` child list,
following the same `termination_by sizeOf` pattern as `NTree.Basic`.

### `NTokens.normalize`

`NTokens.normalize t` is the canonical flat representative: a width-`k` branch of
singleton leaves, where `k = (toList t).length` and each leaf is `NTree.leaf tok`.

The round-trip is immediate—no range argument is needed—since `toList` returns `τ`
values directly and each singleton leaf contributes exactly its token back unchanged.

## WF assumptions and distinctions

| Property | wf needed? |
|----------|-----------|
| `a ≈ b` (definition) | No |
| `normalize t ≈ t` | No |
| `normalize_idempotent` | No |
| `equiv_iff_normalize_eq` | No |
| `byteLen_eq_of_equiv` | Yes (both sides) |
| `get?_eq_of_equiv` | Yes (both sides) |

**Packed-chunk identity vs. byte identity**: two trees with different leaf boundaries
can have the same `toList` (byte identity) while having different chunk payloads
(chunk identity differs).  `normalize` collapses chunk identity: `normalize a = normalize b`
iff `a ≈ b`.  `normalize` does *not* preserve the original chunking.

## Downstream seams

`NShape.extent` is the **leaf count** of a shape: a shape `s` of `extent k` has `k`
leaves.  This is NOT the same as `k` byte positions or `k` token positions, because:

- In `NBytes`, a `NBytes.Payload` leaf contributes its `length` bytes.  A shape of extent 3
  could hold three leaves packing 0, 1, or many bytes each.
- In `NTokens τ`, a leaf is a single token regardless of its value type.

The normal-form interface relates to extent as follows:

- `NBytes.normalize t` produces a **flat** shape of extent `(toList t).length` where
  each leaf is `NBytes.rawPayload 1 b` (exactly one byte).  For a normalized tree only, extent equals
  byte count.
- `NTokens.normalize t` produces a flat shape of extent `(toList t).length` where
  each leaf is a single token.  For a normalized tree only, extent equals token count.

Do not conflate `NShape.extent` (structural leaf count) with `NBytes.byteLen` (byte
count, requires `wf = true`) or `NTokens.tokenCount`.

The dual task (adapters, `NShape`-indexed projections) uses `NShape.extent` and
`NTokens.byteOffset/tokenAtByte` as the scalar projection seam.

## Module layout

```
Silmaril/Prelude/
  NBytes/Equiv/
    Defs.lean          Setoid, normalize
    Thms.lean          Public theorems
    KernelExamples.lean  Kernel regressions
  NTokens/Equiv/
    Defs.lean
    Thms.lean
    KernelExamples.lean
Silmaril/Proofs/Prelude/
  NBytes/Equiv.lean    Proof details
  NTokens/Equiv.lean
```
