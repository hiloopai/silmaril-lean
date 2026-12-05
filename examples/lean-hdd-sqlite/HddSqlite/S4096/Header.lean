module

public import HddSqlite.Candidate
public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS4096
public import Silmaril.Formats.ELF.HeaderSlice.Thms

public section

namespace HddSqlite.S4096

open Silmaril.Formats.ELF
open Generated.LeanHdd.SqliteS4096 (file)

theorem byteLength_eq : file.byteLength = 1208128 := rfl

theorem candidate_checked : HeaderSlice.check (slice file) file.byteLength candidate = true := by
  decide +kernel

theorem headerIs_candidate : HeaderSlice.HeaderIs (byteAt file) file.byteLength candidate := by
  apply (HeaderSlice.check_eq_true_iff (reader := slice file) _).mp candidate_checked
  intro field
  cases field <;> decide +kernel

theorem header_valid : HeaderSlice.Valid file.byteLength candidate := headerIs_candidate.valid

theorem header_unique {header : Header}
    (h : HeaderSlice.HeaderIs (byteAt file) file.byteLength header) : header = candidate :=
  HeaderSlice.headerIs_unique h headerIs_candidate

theorem table_ends :
    candidate.programOffset + candidate.programEntrySize * candidate.programCount = 512 ∧
    candidate.sectionOffset + candidate.sectionEntrySize * candidate.sectionCount = file.byteLength :=
  by decide +kernel

end HddSqlite.S4096
