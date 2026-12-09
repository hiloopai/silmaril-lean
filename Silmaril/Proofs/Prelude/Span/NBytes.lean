module

public import Silmaril.Prelude.Span.NBytes.Defs
import Silmaril.Prelude.NBytes.Binary.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

/-! Proof helpers for `Silmaril.NBytes.sliceSpan?`.
Imported (non-publicly) by `Silmaril.Prelude.Span.NBytes.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.Span.NBytes

open Silmaril Silmaril.NBytes Silmaril.Span

/-- `sliceSpan?` succeeds exactly when the span fits the byte length. -/
theorem slice_eq_some_iff {source : NBytes} {span : Absolute} {result : KBytes} :
    source.sliceSpan? span = some result ↔
    span.Fits source.byteLen ∧ result = source.toKBytes.slice span.start span.length := by
  unfold NBytes.sliceSpan?
  split <;> simp_all [eq_comm]

/-- For well-formed sources, a successful slice has the right byte length and ordered bytes. -/
theorem slice_spec {source : NBytes} (hwf : source.wf = true) {span : Absolute}
    {result : KBytes} (h : source.sliceSpan? span = some result) :
    result.len = span.length ∧
    result.toList = (source.toList.map (fun b => UInt8.ofNat b) |>.drop span.start).take span.length := by
  obtain ⟨fits, rfl⟩ := slice_eq_some_iff.mp h
  simp only [Absolute.Fits, Absolute.stop] at fits
  have hlen : source.toKBytes.len = source.byteLen := NBytes.toKBytes_byteLen_eq hwf
  constructor
  · exact KBytes.len_slice source.toKBytes span.start span.length
  · have hslice : (source.toKBytes.slice span.start span.length).toList =
        (source.toKBytes.toList.drop span.start).take span.length :=
      KBytes.toList_slice source.toKBytes span.start span.length
        (NBytes.toKBytes_wf source) (by rw [hlen]; exact fits)
    rw [hslice, NBytes.toKBytes_toList_eq source]

end Silmaril.Proofs.Prelude.Span.NBytes
