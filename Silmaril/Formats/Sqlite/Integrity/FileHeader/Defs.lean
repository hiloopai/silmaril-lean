module
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs
public import Silmaril.Formats.Sqlite.File.Defs

/-! # Integrity's header and the file reader's header

Two readers decode the 100-byte database header. Integrity's `HeaderAt` keeps
the raw big-endian fields; `File.parseHeader?` checks them and normalizes some:
the page size field 1 becomes 65536, the encoding becomes a `TextEncoding`, and
the incremental-vacuum field becomes a flag. `Header.Agrees` states that the
two denote the same values on every field both read. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- Integrity's raw header and the file reader's header denote the same
values. -/
structure Header.Agrees (raw : Header) (header : File.Header) : Prop where
  pageSize : raw.pageSize = header.pageSize
  writeVersion : raw.writeVersion = header.writeVersion
  readVersion : raw.readVersion = header.readVersion
  reserved : raw.reserved = header.reserved
  changeCounter : raw.changeCounter = header.changeCounter
  pageCount : raw.pageCount = header.rawPageCount
  freelistTrunk : raw.freelistTrunk = header.freelistTrunk
  freelistCount : raw.freelistCount = header.freelistCount
  schemaFormat : raw.schemaFormat = header.schemaFormat
  largestRoot : raw.largestRoot = header.largestRoot
  encoding : File.TextEncoding.ofNat? raw.encoding = some header.encoding
  incrementalVacuum : (raw.incrementalVacuum != 0) = header.incrementalVacuum
  versionValidFor : raw.versionValidFor = header.versionValidFor

instance Header.instDecidableAgrees (raw : Header) (header : File.Header) :
    Decidable (raw.Agrees header) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩⟩

end Silmaril.Formats.Sqlite.Integrity
