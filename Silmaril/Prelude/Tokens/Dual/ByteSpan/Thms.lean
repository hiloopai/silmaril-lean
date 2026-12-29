module

public import Silmaril.Prelude.Tokens.Dual.ByteSpan.Defs
public import Silmaril.Prelude.Tokens.Dual.Thms
import Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan

/-! # Public API: token-index span to byte-span projection

Re-exports `tokenSpanToByteSpan?` and its theorems from the proof module.

## Summary of theorems

| Theorem | Statement |
|---------|-----------|
| `tokenSpanToByteSpan?_eq_none_iff` | Fails iff span does not fit |
| `tokenSpanToByteSpan?_start_eq` | Byte start = prefix sum at token-start |
| `tokenSpanToByteSpan?_stop_eq` | Byte stop = prefix sum at token-stop |
| `tokenSpanToByteSpan?_length_eq` | Byte length = width sum of token range |
| `tokenSpanToByteSpan?_fits_total` | Byte span fits within total byte span |
| `tokenSpanToByteSpan?_compose` | Adjacent spans compose to a contiguous byte span |
| `tokenSpanToByteSpan?_byteSpan_eq_slice` | Denotational commutation with list slice |
| `tokenSpanToByteSpan?_byteIn_ne_none` | In-range byte offsets are covered by `getByByte?` |

## Zero-width tokens and boundary uniqueness

The projection is monotone but **not injective** when zero-width tokens are present:
multiple consecutive token-index boundaries may map to the same byte offset.  This is
expected and correct — no uniqueness of boundary is claimed.

For the `byteIn_ne_none` theorem: if the byte span is non-empty (some token in the
range has positive width), then every byte offset in the range is covered by
`KDTokens.getByByte?`.  Empty byte spans arise when all tokens in the range have
width 0; then no byte offset is in-range and the conclusion holds vacuously. -/

-- Short alias for the proof module namespace used in term-mode delegations below.
private abbrev Pf := @id Unit  -- placeholder; real delegation uses _root_ paths
-- (The `open` below gives access to `prefixByteSum_eq_of_wc` and similar helpers
--  that do NOT have name collisions with the public API.)

@[expose] public section
namespace Silmaril.KDTokens

open Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan

universe u
variable {τ : Type u}

-- ============================================================
-- Prefix byte sum
-- ============================================================

/-- For a canonical `KDTokens`, the tree prefix byte sum equals the list-scan spec. -/
theorem prefixByteSum_eq (ts : KDTokens τ) (n : Nat) :
    ts.val.prefixByteSum n = listPrefixByteSum ts.toList n :=
  prefixByteSum_eq_of_wc (KDTree.canonical_wc ts.property) n

-- ============================================================
-- Failure condition
-- ============================================================

theorem tokenSpanToByteSpan?_eq_none_iff {ts : KDTokens τ} {span : Span.Absolute} :
    ts.tokenSpanToByteSpan? span = none ↔ ¬ span.Fits ts.size :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_eq_none_iff

-- ============================================================
-- Boundary theorems
-- ============================================================

/-- The start of the projected byte span is the prefix byte sum at the token-span start.

**Zero-width caveat**: equal adjacent boundaries mean some tokens in between have width 0. -/
theorem tokenSpanToByteSpan?_start_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.start = listPrefixByteSum ts.toList span.start :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_start_eq h

/-- The stop of the projected byte span is the prefix byte sum at the token-span stop. -/
theorem tokenSpanToByteSpan?_stop_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.stop = listPrefixByteSum ts.toList span.stop :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_stop_eq h

-- ============================================================
-- Range size
-- ============================================================

/-- Byte span length = sum of token widths in the index range. -/
theorem tokenSpanToByteSpan?_length_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.length =
      (((ts.toList.drop span.start).take span.length).map Prod.snd).sum :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_length_eq h

/-- The projected byte span fits within the total byte span of the sequence. -/
theorem tokenSpanToByteSpan?_fits_total {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.stop ≤ ts.byteSpan :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_fits_total h

-- ============================================================
-- Composition
-- ============================================================

/-- Adjacent token spans compose: the projected byte spans are contiguous and their
concatenation is the byte projection of the combined token span.

No assertion is made about the boundary token index uniqueness (it is not unique when
zero-width tokens are present). -/
theorem tokenSpanToByteSpan?_compose {ts : KDTokens τ} {a m n : Nat}
    (hfitAB : (⟨a, m + n⟩ : Span.Absolute).Fits ts.size) :
    ∃ (ba bb : Span.Absolute),
      ts.tokenSpanToByteSpan? ⟨a, m⟩ = some ba ∧
      ts.tokenSpanToByteSpan? ⟨a + m, n⟩ = some bb ∧
      ba.stop = bb.start ∧
      ts.tokenSpanToByteSpan? ⟨a, m + n⟩ = some ⟨ba.start, ba.length + bb.length⟩ :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_compose hfitAB

-- ============================================================
-- Denotational commutation with toList slice
-- ============================================================

/-- The byte length of the projected span equals the byte span of the denotational
sub-list slice, confirming that the projection is entirely determined by the
in-order (value, width) list. -/
theorem tokenSpanToByteSpan?_byteSpan_eq_slice {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.length =
      (KDTokens.ofList ((ts.toList.drop span.start).take span.length)).byteSpan := by
  rw [byteSpan_eq, toList_ofList]
  exact tokenSpanToByteSpan?_length_eq h

-- ============================================================
-- Byte membership agrees with getByByte?
-- ============================================================

/-- For any byte offset within the projected byte span, `getByByte?` returns a value.

**Prerequisite**: `byteSpan.length > 0` (equivalently, some token in the range has
positive width).  When all tokens in the range have width 0, the byte span is `[s, s)`,
no byte offset qualifies, and the result holds vacuously. -/
theorem tokenSpanToByteSpan?_byteIn_ne_none {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan)
    {byteOffset : Nat}
    (hlo : byteSpan.start ≤ byteOffset) (hhi : byteOffset < byteSpan.stop) :
    ts.getByByte? byteOffset ≠ none :=
  _root_.Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan.tokenSpanToByteSpan?_byteIn_ne_none h hlo hhi

end Silmaril.KDTokens
