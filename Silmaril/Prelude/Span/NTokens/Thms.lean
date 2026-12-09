module

public import Silmaril.Prelude.Span.NTokens.Defs
import Silmaril.Prelude.NTokens.Binary.Thms
import Silmaril.Prelude.Tokens.Thms
import Silmaril.Proofs.Prelude.Span.NTokens

/-! # Span adapter for `NTokens`: theorems

## Boundary / result characterization
* `sliceSpan?_eq_some_iff` — succeeds ↔ `span.Fits source.tokenCount`.
* `sliceSpan?_eq_none_iff` — fails ↔ span is out of range.

## Denotation (require `source.wf = true`)
* `size_sliceSpan?` — `result.size = span.length`.
* `toList_sliceSpan?` — ordered sublist: `result.toList = (source.toList.drop span.start).take span.length`.
* `get?_sliceSpan?` — indexed lookup commutes across the boundary.

## No structural inverse
The slice result is a `KTokens τ` (binary canonical sequence), not an `NTokens`.
-/

@[expose] public section
namespace Silmaril.NTokens

open Silmaril.Span Silmaril.Proofs.Prelude.Span.NTokens

universe u
variable {τ : Type u}

-- ============================================================
-- Success / rejection denotation for sliceSpan?
-- ============================================================

/-- `sliceSpan?` succeeds exactly when the span fits the token count. -/
theorem sliceSpan?_eq_some_iff {source : NTokens τ} {span : Absolute}
    {result : KTokens τ} :
    source.sliceSpan? span = some result ↔
    span.Fits source.tokenCount ∧
    result = source.toKTokens.slice span.start span.length :=
  Silmaril.Proofs.Prelude.Span.NTokens.slice_eq_some_iff

theorem sliceSpan?_eq_none_iff {source : NTokens τ} {span : Absolute} :
    source.sliceSpan? span = none ↔ ¬ span.Fits source.tokenCount := by
  unfold NTokens.sliceSpan?
  split <;> simp_all

-- ============================================================
-- Count commutation: size of slice equals span length
-- ============================================================

/-- For well-formed sources, the binary result has exactly `span.length` tokens. -/
theorem size_sliceSpan? {source : NTokens τ} (hwf : source.wf = true)
    {span : Absolute} {result : KTokens τ}
    (h : source.sliceSpan? span = some result) :
    result.size = span.length :=
  (Silmaril.Proofs.Prelude.Span.NTokens.slice_spec hwf h).1

-- ============================================================
-- Order projection: toList of slice equals sublist of source
-- ============================================================

/-- For well-formed sources, the ordered token list of the binary slice equals the
    corresponding sublist of the source's in-order traversal. -/
theorem toList_sliceSpan? {source : NTokens τ} (hwf : source.wf = true)
    {span : Absolute} {result : KTokens τ}
    (h : source.sliceSpan? span = some result) :
    result.toList = (source.toList.drop span.start).take span.length :=
  (Silmaril.Proofs.Prelude.Span.NTokens.slice_spec hwf h).2

-- ============================================================
-- Index commutation: get? on slice equals get? on source
-- ============================================================

/-- For well-formed sources, indexed lookup on the binary slice agrees with the source. -/
theorem get?_sliceSpan? {source : NTokens τ} (hwf : source.wf = true)
    {span : Absolute} {result : KTokens τ}
    (h : source.sliceSpan? span = some result)
    (index : Nat) :
    result.get? index =
    if index < span.length then source.get? (span.start + index) else none := by
  obtain ⟨_, rfl⟩ := sliceSpan?_eq_some_iff.mp h
  simp [KTokens.get?_slice, NTokens.get?_toKTokens hwf]

end Silmaril.NTokens
