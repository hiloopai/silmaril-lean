module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs

/-! # Project the lossless file header into the existing integrity model -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

/-- Unsigned words consumed by integrity checks. In particular `pageCount`
is the word at 28 even if stale, and `pageSizeField` preserves the sentinel.
This projection alone asserts no validation. -/
def toIntegrity (h : Raw) : Integrity.Header where
  pageSizeField := h.value .pageSize
  writeVersion := h.value .writeVersion
  readVersion := h.value .readVersion
  reserved := h.value .reserved
  changeCounter := h.value .changeCounter
  pageCount := h.value .pageCount
  freelistTrunk := h.value .freelistTrunk
  freelistCount := h.value .freelistCount
  schemaFormat := h.value .schemaFormat
  largestRoot := h.value .largestRoot
  encoding := h.value .encoding
  incrementalVacuum := h.value .incrementalVacuum
  versionValidFor := h.value .versionValidFor

end Silmaril.Formats.Sqlite.File.Header.Raw
