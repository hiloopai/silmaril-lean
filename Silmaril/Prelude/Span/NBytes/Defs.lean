module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.NBytes.Binary.Defs

/-! # Half-open absolute span adapter for `NBytes` (`Silmaril.Span.NBytes`)

Spans are half-open byte intervals `[start, start + length)` over n-ary byte storage.
The `Fits` check uses the source's cached `byteLen`; for well-formed sources this equals
the actual byte length.

The n-ary representation has no native slice operation; slicing is performed via the binary
projection:

  `sliceSpan? source span` ≡ `source.toKBytes.slice span.start span.length`

returning the slice as a `KBytes` when the span fits, and `none` otherwise.

## Design

* **Fits check**: `span.Fits source.byteLen` (checks `span.start + span.length ≤ byteLen`).
* **Projection seam**: the slice result is a `KBytes`; callers may convert back to n-ary via
  `NBytes.ofKBytes` if needed.  No structural inverse is claimed.
* **Well-formedness requirement**: denotation theorems (byte length, byte list) require
  `source.wf = true`; the `Fits` check and `Option` constructor are unconditional.
-/

@[expose] public section
namespace Silmaril.NBytes

/-- Slice the half-open byte window from an n-ary byte tree.
    Returns the slice as a binary byte rope when the span fits the source's cached byte
    length; `none` if the span is out of range.
    For well-formed sources the byte denotation and length of the result equal those of the
    corresponding sublist of `source.toList.map UInt8.ofNat`. -/
def sliceSpan? (source : NBytes) (span : Span.Absolute) : Option KBytes :=
  if span.Fits source.byteLen then
    some (source.toKBytes.slice span.start span.length)
  else none

end Silmaril.NBytes
