module

public import Silmaril.Formats.ELF.Types

@[expose] public section

namespace HddSqlite

/-- Fixed fields from the SQLite 3.54.1 producer's readelf candidate. -/
def candidate : Silmaril.Formats.ELF.Header where
  osABI := 0
  abiVersion := 0
  fileType := 3
  machine := 62
  version := 1
  entry := 0
  programOffset := 64
  sectionOffset := 1206272
  flags := 0
  headerSize := 64
  programEntrySize := 56
  programCount := 8
  sectionEntrySize := 64
  sectionCount := 29
  sectionNameIndex := 28

end HddSqlite
