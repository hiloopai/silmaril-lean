module

public import Silmaril.Prelude.Span.NBytes.Defs
import Silmaril.Prelude.NBytes.Binary.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Span.NBytes

/-! # Span adapter for `NBytes`: theorems

## Boundary / result characterization
* `sliceSpan?_eq_some_iff` — succeeds ↔ `span.Fits source.byteLen`.
* `sliceSpan?_eq_none_iff` — fails ↔ span is out of range.

## Denotation (require `source.wf = true`)
* `len_sliceSpan?` — `result.len = span.length` (unconditional).
* `toList_sliceSpan?` — ordered sublist: `result.toList = (source.toList.map UInt8.ofNat |>.drop span.start).take span.length`.

## No structural inverse
The slice result is a `KBytes` (binary rope), not an `NBytes`.
-/

@[expose] public section
namespace Silmaril.NBytes

open Silmaril.Span Silmaril.Proofs.Prelude.Span.NBytes

-- ============================================================
-- Success / rejection denotation for sliceSpan?
-- ============================================================

/-- `sliceSpan?` succeeds exactly when the span fits the byte length. -/
theorem sliceSpan?_eq_some_iff {source : NBytes} {span : Absolute} {result : KBytes} :
    source.sliceSpan? span = some result ↔
    span.Fits source.byteLen ∧ result = source.toKBytes.slice span.start span.length :=
  Silmaril.Proofs.Prelude.Span.NBytes.slice_eq_some_iff

theorem sliceSpan?_eq_none_iff {source : NBytes} {span : Absolute} :
    source.sliceSpan? span = none ↔ ¬ span.Fits source.byteLen := by
  unfold NBytes.sliceSpan?
  split <;> simp_all

-- ============================================================
-- Length: len of slice equals span length (unconditional)
-- ============================================================

/-- The binary slice always has the requested byte length. -/
theorem len_sliceSpan? {source : NBytes} {span : Absolute} {result : KBytes}
    (h : source.sliceSpan? span = some result) :
    result.len = span.length := by
  obtain ⟨_, rfl⟩ := sliceSpan?_eq_some_iff.mp h
  exact KBytes.len_slice source.toKBytes span.start span.length

-- ============================================================
-- Order projection: toList of slice equals sublist of source
-- ============================================================

/-- For well-formed sources, the byte list of the slice equals the corresponding sublist of
    `source.toList.map UInt8.ofNat` (the n-ary byte stream embedded into `UInt8`). -/
theorem toList_sliceSpan? {source : NBytes} (hwf : source.wf = true)
    {span : Absolute} {result : KBytes}
    (h : source.sliceSpan? span = some result) :
    result.toList =
    (source.toList.map (fun b => UInt8.ofNat b) |>.drop span.start).take span.length :=
  (Silmaril.Proofs.Prelude.Span.NBytes.slice_spec hwf h).2

end Silmaril.NBytes
