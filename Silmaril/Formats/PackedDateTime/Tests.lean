module

import Silmaril.Formats.PackedDateTime.Thms
meta import Silmaril.Formats.PackedDateTime.Defs
meta import Silmaril.Formats.DateInterop.Conversion.Defs

open Silmaril.Formats.PackedDateTime
open Silmaril.Formats.ISO8601 (LocalDateTime)

-- The CPython 3.13.5 %y split corresponds to this particular pivot.
#guard (Compact.parse? 1969 "6901010000").map LocalDateTime.date = some ⟨1969, 1, 1⟩
#guard (Compact.parse? 1969 "6812312359").map LocalDateTime.date = some ⟨2068, 12, 31⟩
#guard (Compact.parse? 1970 "6901010000").map LocalDateTime.date = some ⟨2069, 1, 1⟩
#guard (Compact.parse? 9900 "9912312359").map LocalDateTime.date = some ⟨9999, 12, 31⟩
#guard Compact.parse? 9901 "0001010000" = none
#guard (Compact.parse? 0 "0002292359").bind (Compact.render? 0) = some "0002292359"
#guard (Compact.parse? 1969 "6912312359").map (·.localTicks.ticks) = some (-60000000000)

#guard Compact.parse? 1900 "0002290000" = none
#guard Compact.parse? 2000 "0002292400" = none
#guard Compact.parse? 2000 "0002290060" = none
#guard Compact.parse? 2000 "000229000" = none
#guard Compact.parse? 2000 "0002290000Z" = none
#guard Compact.parse? 2000 "００02290000" = none
#guard Compact.parse? 2000 "+0002290000" = none
#guard ((LocalDateTime.ofCivil ⟨2000, 2, 29⟩ 3 4 1 0).toOption.bind
  (Compact.render? 2000)) = none
#guard ((LocalDateTime.ofCivil ⟨2000, 2, 29⟩ 3 4 0 1).toOption.bind
  (Compact.render? 2000)) = none
#guard (Compact.parse? 1969 "6812312359").bind (Compact.render? 1968) = none

-- The sign applies to the full magnitude. Implicit leading zeros include year zero.
#guard Packed.toCivil? (-99991231) = some ⟨-9999, 12, 31⟩
#guard Packed.toCivil? 99991231 = some ⟨9999, 12, 31⟩
#guard Packed.toCivil? 229 = some ⟨0, 2, 29⟩
#guard Packed.ofCivil? ⟨-1, 1, 1⟩ = some (-10101)
#guard Packed.toCivil? (-229) = none
#guard Packed.toCivil? 0 = none
#guard Packed.toCivil? (-100000101) = none
#guard Packed.toCivil? 100000101 = none
#guard Packed.toCivil? 19000229 = none
#guard Packed.toCivil? 20001301 = none
#guard Packed.ofCivil? ⟨0, 2, 30⟩ = none

-- Within a negative year the packed integers decrease as the epoch days increase.
#guard (-10101 : Int) > -10102
#guard (Packed.toParquetDate? (-10101)).map (·.toInt) = some (-719893)
#guard (Packed.toParquetDate? (-10102)).map (·.toInt) = some (-719892)
#guard Packed.toParquetDate? 19691231 = some (-1)
#guard Packed.toParquetDate? 19700101 = some 0
#guard Packed.ofParquetDate? (-1) = some 19691231
#guard Packed.ofParquetDate? 2147483647 = none
#guard (Packed.toParquetDate? 19691231).map
  (fun value => (Silmaril.Formats.DateInterop.Date32.widen value).toInt) = some (-86400000)
