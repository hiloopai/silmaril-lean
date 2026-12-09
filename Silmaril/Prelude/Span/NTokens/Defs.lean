module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.NTokens.Binary.Defs

/-! # Half-open absolute span adapter for `NTokens` (`Silmaril.Span.NTokens`)

Spans are half-open token intervals `[start, start + length)` over n-ary token storage.
The `Fits` check uses the source's cached `tokenCount`; for well-formed sources this equals
the actual token count.

The n-ary representation has no native slice operation; slicing is performed via the binary
projection:

  `sliceSpan? source span` ≡ `source.toKTokens.slice span.start span.length`

returning the slice as a `KTokens τ` when the span fits, and `none` otherwise.

## Design

* **Fits check**: `span.Fits source.tokenCount` (checks `span.start + span.length ≤ tokenCount`).
* **Projection seam**: the slice result is a `KTokens τ`; callers may convert back to n-ary via
  `NTokens.ofKTokens` if needed.  No structural inverse is claimed.
* **Well-formedness requirement**: denotation theorems (count, lookup, ordered list) hold
  only when `source.wf = true`; the `Fits` check and `Option` constructor are unconditional.
-/

@[expose] public section
namespace Silmaril.NTokens

universe u
variable {τ : Type u}

/-- Slice the half-open token window from an n-ary token tree.
    Returns the slice as a canonical binary sequence when the span fits the
    source's cached token count; `none` if the span is out of range.
    For well-formed sources the denotation, count, and lookup of the result
    equal those of the corresponding sublist of `source.toList`. -/
def sliceSpan? (source : NTokens τ) (span : Span.Absolute) : Option (KTokens τ) :=
  if span.Fits source.tokenCount then
    some (source.toKTokens.slice span.start span.length)
  else none

end Silmaril.NTokens
