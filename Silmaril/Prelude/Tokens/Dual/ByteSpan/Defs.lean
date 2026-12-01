module

public import Silmaril.Prelude.Tokens.Dual.Defs
public import Silmaril.Prelude.Span.Defs

/-! # Token-index span to byte-span projection for `KDTokens`

A *token-index span* `[start, stop)` selects `stop − start` consecutive tokens.
Its *byte-span projection* is the half-open byte range
`[prefixByteSum start, prefixByteSum stop)`, where the *prefix byte sum* at index
`n` is the total width of all tokens strictly before position `n`.

## Zero-width tokens and boundary uniqueness

Zero-width tokens are fully supported:

* A token span that contains only zero-width tokens projects to an **empty** byte
  span (`start = stop`).  This is correct and not an error.
* The mapping from token-index boundaries to byte offsets is **not injective** when
  zero-width tokens are present: adjacent token boundaries may share the same byte
  offset.  No injectivity is claimed here or in the proof files.

The boundary offset `prefixByteSum n` locates where token `n` *starts*, not which
byte falls "inside" token `n`.  Byte *membership* (whether a byte offset lands
strictly inside a token's span) is a separate, weaker concept covered by
`KDTokens.getByByte?` and its denotational law.

## Generic weighted-prefix component

`List.prefixNatSum weight xs n` computes `((xs.take n).map weight).sum`.  It
specialises to `listPrefixByteSum` for width-annotated token lists and is reusable
for any `Nat`-weighted element type (e.g. future n-ary extent weights,
byte-only `KBTokens` widths).

The `KDTree.prefixByteSum` tree operation descends using cached subtree byte spans,
taking O(depth) time on a balanced tree.  It is proved equal to the list-scan spec
`listPrefixByteSum` for any `WellCounted` tree (see
`Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan`).  No formal complexity bound is
stated here. -/

@[expose] public section
namespace Silmaril

universe u
variable {τ : Type u}

/-! ### Generic weighted-prefix sum (list denotation) -/

/-- Sum of `weight p` for the first `n` elements of `xs`:
`((xs.take n).map weight).sum`.
Reusable for any `Nat`-weighted element type. -/
def List.prefixNatSum {α : Type u} (weight : α → Nat) (xs : List α) (n : Nat) : Nat :=
  ((xs.take n).map weight).sum

/-- Prefix byte sum: sum of token widths for the first `n` tokens in a width-annotated
list.  This is the pure denotational specification for `KDTree.prefixByteSum`. -/
abbrev listPrefixByteSum (xs : List (τ × Nat)) (n : Nat) : Nat :=
  List.prefixNatSum (·.2) xs n

/-! ### KDTree prefix byte sum (O(log n) tree descent) -/

namespace KDTree

/-- Prefix byte sum by tree descent.

Uses the cached `byteSpan` and `tokenCount` of the left subtree to decide, in O(1),
whether to recurse left (if `n ≤ l.tokenCount`) or add the full left span plus the
centre width and recurse right.

When the tree is `WellCounted`, this equals `listPrefixByteSum tree.toList n`
(proved in `Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan`).  The descent takes
O(depth) time; the depth is O(log tokenCount) for a canonical left-packed tree.
No formal complexity proof is given here. -/
def prefixByteSum : KDTree τ → Nat → Nat
  | .empty,            _     => 0
  | .node _ _ l _ w r, n     =>
    if n ≤ l.tokenCount then l.prefixByteSum n
    else l.byteSpan + w + r.prefixByteSum (n - l.tokenCount - 1)

end KDTree

/-! ### KDTokens: token-index span to byte-span projection -/

namespace KDTokens

/-- Project a token-index span to a byte span.

`ts.tokenSpanToByteSpan? span` returns `some byteSpan` exactly when `span` fits
within the token count of `ts` (i.e. `span.stop ≤ ts.size`), where:

```
byteSpan.start = listPrefixByteSum ts.toList span.start
byteSpan.stop  = listPrefixByteSum ts.toList span.stop
```

Returns `none` when the span does not fit.

**Boundary uniqueness caveat**: the projection `tokenIndex ↦ prefixByteSum` is
monotone but not injective when zero-width tokens are present.  The result byte
span may be empty even for a non-empty token span. -/
def tokenSpanToByteSpan? (ts : KDTokens τ) (span : Span.Absolute) : Option Span.Absolute :=
  if span.Fits ts.size then
    let byteStart := ts.val.prefixByteSum span.start
    let byteStop  := ts.val.prefixByteSum span.stop
    some ⟨byteStart, byteStop - byteStart⟩
  else none

end KDTokens

end Silmaril
