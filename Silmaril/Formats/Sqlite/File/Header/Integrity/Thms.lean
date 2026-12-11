module

public import Silmaril.Formats.Sqlite.File.Header.Integrity.Defs
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity.Bridge

public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

theorem headerAt_iff (b : Bytes) (raw : Raw) (h : Sqlite.Integrity.Header)
    (seen : Raw.Observed (View.ofBytes b) raw) :
    Sqlite.Integrity.HeaderAt b h ↔
      (∀ i < 16, (View.ofBytes b).get? i = headerMagic[i]?) ∧
      (View.ofBytes b).be? 21 3 = some (64 * 65536 + 32 * 256 + 32) ∧ h = raw.toIntegrity :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity.headerAt_iff b raw h seen

theorem headerAt_of_parseHeader? (b : Bytes) (raw : Raw) (h : File.Header)
    (seen : Raw.Observed (View.ofBytes b) raw) (parsed : parseHeader? b = some h) :
    Sqlite.Integrity.HeaderAt b raw.toIntegrity :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity.headerAt_of_parseHeader? b raw h seen parsed

theorem headerAt_agrees (b : Bytes) (i : Sqlite.Integrity.Header) (h : File.Header)
    (wire : Sqlite.Integrity.HeaderAt b i) (parsed : parseHeader? b = some h) :
    i.pageSize = h.pageSize ∧ i.reserved = h.reserved ∧ i.changeCounter = h.changeCounter ∧
    i.pageCount = h.rawPageCount ∧ i.freelistTrunk = h.freelistTrunk ∧
    i.freelistCount = h.freelistCount ∧ i.versionValidFor = h.versionValidFor :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity.headerAt_agrees b i h wire parsed

end Silmaril.Formats.Sqlite.File.Header.Raw
