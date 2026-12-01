module

public import Silmaril.Prelude.Span.KBytes.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Span.KBytes

public section

namespace Silmaril.KBytes

open Silmaril.Proofs.Prelude.Span.KBytes

theorem sliceSpan?_eq_some_iff {source result : KBytes} {span : Span.Absolute} :
    source.sliceSpan? span = some result ↔
      span.Fits source.len ∧ result = source.slice span.start span.length :=
  slice_eq_some_iff

theorem sliceSpan?_spec {source result : KBytes} {span : Span.Absolute} (wf : source.wf = true)
    (h : source.sliceSpan? span = some result) :
    result.wf = true ∧ result.len = span.length ∧
      result.toList = (source.toList.drop span.start).take span.length :=
  slice_spec wf h

theorem readSpanLE?_eq (source : KBytes) (span : Span.Absolute) (wf : source.wf = true) :
    source.readSpanLE? span =
      if span.Fits source.toList.length then
        some (leVal ((source.toList.drop span.start).take span.length))
      else none :=
  readLE_eq source wf span.start span.length

namespace SpanLayout

theorem length_eraseSpanLayout (source : KBytes) (wf : source.wf = true) :
    source.eraseSpanLayout.length = source.len :=
  length_erase source wf

theorem reconstruct_eq_none_iff {source : KBytes} {layout : SpanLayout} {start : Nat} :
    layout.reconstruct source start = none ↔ ¬ (layout.spanAt start).Fits source.len :=
  Silmaril.Proofs.Prelude.Span.KBytes.reconstruct_eq_none_iff

/-- A successful rebuild retains every leaf boundary and computes correct length caches. -/
theorem erase_reconstruct {source result : KBytes} {layout : SpanLayout} {start : Nat}
    (h : layout.reconstruct source start = some result) :
    result.eraseSpanLayout = layout ∧ result.len = layout.length ∧ result.wf = true :=
  reconstruct_layout h

/-- A well-formed source supplies exactly the bytes of the given window. -/
theorem toList_reconstruct {source result : KBytes} {layout : SpanLayout} {start : Nat}
    (wf : source.wf = true) (h : layout.reconstruct source start = some result) :
    result.toList = (source.toList.drop start).take layout.length :=
  Silmaril.Proofs.Prelude.Span.KBytes.toList_reconstruct wf h

/-- Supplying the original well-formed source recovers its layout and represented bytes.
The byte equivalence allows a rebuilt leaf to discard digits beyond its length. -/
theorem reconstruct_eraseSpanLayout (source : KBytes) (wf : source.wf = true) :
    ∃ result, source.eraseSpanLayout.reconstruct source 0 = some result ∧
      result.eraseSpanLayout = source.eraseSpanLayout ∧ result ≈ source :=
  reconstruct_erase source wf

end SpanLayout

end Silmaril.KBytes
