module

public import Silmaril.Formats.Charsets.ShiftJis.Defs

/-!
# Shift_JIS: pointers and single bytes

The pointer arithmetic and the single-byte rules of the three profiles, by `decide`. The
double-byte tables are built at run time from their runs, so their coverage (pointer counts,
whole-table digests against the generator, variant differences) is checked by evaluation in
`ShiftJis.Tests`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.ShiftJis

open Silmaril.Formats.Charsets

theorem pointer?_corners :
    pointer? 0x81 0x40 = some 0 ∧ pointer? 0x81 0x7E = some 62 ∧ pointer? 0x81 0x80 = some 63 ∧
      pointer? 0x81 0xFC = some 187 ∧ pointer? 0x9F 0xFC = some 5827 ∧
      pointer? 0xE0 0x40 = some 5828 ∧ pointer? 0xEF 0xFC = some 8835 ∧
      pointer? 0xF0 0x40 = some 8836 ∧ pointer? 0xF9 0xFC = some 10715 ∧
      pointer? 0xFC 0xFC = some 11279 := by
  decide

theorem pointer?_invalid_trail : ∀ t ∈ ([0x00, 0x3F, 0x7F, 0xFD, 0xFF] : List UInt8),
    pointer? 0x81 t = none := by
  decide

theorem single_jisX0208 :
    Profile.single .jisX0208 0x5C = some '¥' ∧ Profile.single .jisX0208 0x7E = some '‾' ∧
      Profile.single .jisX0208 0x00 = some '\x00' ∧ Profile.single .jisX0208 0x80 = none ∧
      Profile.single .jisX0208 0xA0 = none ∧ Profile.single .jisX0208 0xA1 = some '｡' ∧
      Profile.single .jisX0208 0xDF = some 'ﾟ' ∧ Profile.single .jisX0208 0xF0 = none := by
  decide

theorem single_windows31j :
    Profile.single .windows31j 0x5C = some '\\' ∧ Profile.single .windows31j 0x7E = some '~' ∧
      Profile.single .windows31j 0x80 = none ∧ Profile.single .windows31j 0xA0 = none ∧
      Profile.single .windows31j 0xFD = none := by
  decide

theorem single_whatwg :
    Profile.single .whatwg 0x5C = some '\\' ∧ Profile.single .whatwg 0x80 = some '\x80' ∧
      Profile.single .whatwg 0xA0 = none ∧ Profile.single .whatwg 0xFD = none := by
  decide

theorem isLead_differs : Profile.isLead .jisX0208 0xF0 = false ∧
    Profile.isLead .windows31j 0xF0 = true ∧ Profile.isLead .whatwg 0xFC = true := by
  decide

theorem whatwg_eudc : Profile.double .whatwg 8836 = some (Char.ofNat 0xE000) ∧
    Profile.double .whatwg 10715 = some (Char.ofNat 0xE757) := by
  decide

end Silmaril.Formats.Charsets.ShiftJis

end
