module

public import Silmaril.Formats.Xml.Located.Defs

@[expose] public section

/-! # Located XML profile facts -/

namespace Silmaril.Formats.Xml

open Silmaril.Formats.Parser
open Silmaril.Span

/-- The located profile is sound for the existing XML byte relation. -/
theorem located_support_le_xml : ParseCST.support locatedSpan ≤ Adapter.xmlRel := by
  intro source document h
  exact locatedRel_sound h

/-- Every located root span is bounded by its original source. -/
theorem located_span_fits (w : locatedCST.Cst) :
    w.rootSpan.Fits w.source.length := w.root_fits

/-- The concrete root bytes are the source slice named by the recorded span. -/
theorem located_root_bytes_eq_slice (w : locatedCST.Cst) :
    (w.source.drop w.rootSpan.start).take w.rootSpan.length = w.rootBytes := w.root_slice

/-- Leading and trailing source padding is preserved as trivia. -/
theorem located_trivia_is_source_padding (w : locatedCST.Cst) :
    w.source = w.leadingTrivia ++ w.rootBytes ++ w.trailingTrivia := w.source_eq_parts

end Silmaril.Formats.Xml
