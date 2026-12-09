module

public import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs

public section
namespace Silmaril.Formats.Sqlite.File.LeafCatalog

/-- Success preserves all catalog fields, header metadata and ordered logical
entries under the packed-leaf reader. -/
theorem encode_reopens {s : Snapshot} {bytes : Bytes} (h : encode s = .ok bytes) :
    (open? bytes).map Snapshot.contents = some s.contents := by
  unfold encode at h
  split at h <;> grind

end Silmaril.Formats.Sqlite.File.LeafCatalog
