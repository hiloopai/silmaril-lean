module

public import Silmaril.Formats.Sqlite.File.Header.Integrity.Defs
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs
import Silmaril.Formats.Sqlite.Integrity.Layout.Thms
import Silmaril.Formats.Sqlite.File.Header.Count.Thms
import Silmaril.Formats.Sqlite.File.Header.Raw.Thms

public section
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.File
open Silmaril.Formats.Sqlite.File.Header
namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity

theorem headerAt_iff (b : Bytes) (raw : Raw) (h : Sqlite.Integrity.Header)
    (seen : Raw.Observed (View.ofBytes b) raw) :
    Sqlite.Integrity.HeaderAt b h ↔
      (∀ i < 16, (View.ofBytes b).get? i = headerMagic[i]?) ∧
      (View.ofBytes b).be? 21 3 = some (64 * 65536 + 32 * 256 + 32) ∧ h = raw.toIntegrity := by
  have build (magic : ∀ i < 16, (View.ofBytes b).get? i = headerMagic[i]?)
      (fractions : (View.ofBytes b).be? 21 3 = some (64 * 65536 + 32 * 256 + 32)) :
      Sqlite.Integrity.HeaderAt b raw.toIntegrity :=
    ⟨magic, fractions, seen.readBE? .pageSize, seen.readBE? .writeVersion,
      seen.readBE? .readVersion, seen.readBE? .reserved, seen.readBE? .changeCounter,
      seen.readBE? .pageCount, seen.readBE? .freelistTrunk, seen.readBE? .freelistCount,
      seen.readBE? .schemaFormat, seen.readBE? .largestRoot, seen.readBE? .encoding,
      seen.readBE? .incrementalVacuum, seen.readBE? .versionValidFor⟩
  constructor
  · intro atHeader
    exact ⟨atHeader.magic, atHeader.fractions, atHeader.unique (build atHeader.magic atHeader.fractions)⟩
  · rintro ⟨magic, fractions, rfl⟩
    exact build magic fractions

theorem headerAt_of_parseHeader? (b : Bytes) (raw : Raw) (h : File.Header)
    (seen : Raw.Observed (View.ofBytes b) raw) (parsed : parseHeader? b = some h) :
    Sqlite.Integrity.HeaderAt b raw.toIntegrity := by
  apply (headerAt_iff _ _ _ seen).mpr
  obtain ⟨magic, frac⟩ := File.Header.read?_fixed (View.ofBytes b) h parsed
  exact ⟨magic, frac, rfl⟩

theorem headerAt_agrees (b : Bytes) (i : Sqlite.Integrity.Header) (h : File.Header)
    (wire : Sqlite.Integrity.HeaderAt b i) (parsed : parseHeader? b = some h) :
    i.pageSize = h.pageSize ∧ i.reserved = h.reserved ∧ i.changeCounter = h.changeCounter ∧
    i.pageCount = h.rawPageCount ∧ i.freelistTrunk = h.freelistTrunk ∧
    i.freelistCount = h.freelistCount ∧ i.versionValidFor = h.versionValidFor := by
  have fields := File.Header.read?_fields (Sqlite.Integrity.fileView b) h parsed
  simpa only [View.readBE?_view, wire.pageSizeField, wire.reserved, wire.changeCounter,
    wire.pageCount, wire.freelistTrunk, wire.freelistCount, wire.versionValidFor,
    Option.map_some, Option.some.injEq, Sqlite.Integrity.Header.pageSize,
    Sqlite.Integrity.pageSizeOfField] using fields

end Silmaril.Proofs.Formats.Sqlite.File.Header.Integrity
