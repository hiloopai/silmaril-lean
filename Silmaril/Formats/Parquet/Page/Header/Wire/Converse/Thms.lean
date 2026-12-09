module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Defs
import Silmaril.Formats.ThriftCompact.Wire.Converse.Thms
import Silmaril.Proofs.Formats.Parquet.Page.Header.Wire

/-! Converse for V2 page headers on the admitted Compact grammar.

When `readHeaderPrefix` returns a data page V2 header and the window reaches no
field of an unsupported Compact type (`ThriftCompact.Wire.ReachesUnsupported`),
the consumed prefix is in `HeaderV2Wire` with that header. The condition is
stated independently of `HeaderV2Wire` and of the reader. On V2 headers the
reader accepts, it is also necessary (`readHeaderPrefix_supported_iff`). Headers
the reader accepts that reach `i8`, `double`, `list`, `set`, `map` or `uuid`
fields, such as unknown fields with those types, are not covered. -/

public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

open ThriftCompact ThriftCompact.Wire

/-- A V2 header read on the admitted grammar is related to its consumed prefix. -/
theorem readHeaderPrefix_converse {limits : HeaderLimits} {window : Bytes}
    {header : Header} {consumed : Nat} {data : DataV2}
    (read : readHeaderPrefix limits window = .ok (header, consumed))
    (kind : header.kind = .dataV2 data)
    (supported : ¬ ReachesUnsupported limits.varintMode 0 window.toList) :
    ∃ bytes rest, window.toList = bytes ++ rest ∧ consumed = bytes.length ∧
      HeaderV2Wire limits bytes header :=
  Proofs.Formats.Parquet.Page.HeaderWire.readHeaderPrefix_converse read kind supported

/-- On V2 headers the reader accepts, the admission condition holds exactly when
the consumed prefix is in `HeaderV2Wire`. -/
theorem readHeaderPrefix_supported_iff {limits : HeaderLimits} {window : Bytes}
    {header : Header} {consumed : Nat} {data : DataV2}
    (read : readHeaderPrefix limits window = .ok (header, consumed))
    (kind : header.kind = .dataV2 data) :
    ¬ ReachesUnsupported limits.varintMode 0 window.toList ↔
      ∃ bytes rest, window.toList = bytes ++ rest ∧ consumed = bytes.length ∧
        HeaderV2Wire limits bytes header := by
  refine ⟨readHeaderPrefix_converse read kind, ?_⟩
  rintro ⟨bytes, rest, split, -, fields, wire, -⟩
  exact split ▸ wire.not_reaches rest

end Silmaril.Formats.Parquet.Page.HeaderWire
