module

import Silmaril.Dwarf.Macros.Thms
import Silmaril.Dwarf.Macros.HistoryChecks

/-! # Macro byte grammar tests by kernel reduction -/

namespace Silmaril.Dwarf.Macros.Checks

def scan (bs : Bytes) (endian := Wire.Endian.little) (profile := Profile.dwarf5) :
    Option (List Records) :=
  (scanSection endian profile ⟨bs.toArray⟩).toOption

def schema : Bytes := [5,0,4,2, 1,2,15,8, 224,3,13,9,39]

theorem vendor : scan (schema ++ [224,127,2,0,3,1,2,3,0]) =
    some [⟨0,22, ⟨some .dwarf32, none, [(1,[15,8]),(224,[13,9,39])]⟩,
      [.extension 224 [.signed (-1),.bytes [0,3],.unsigned 197121]]⟩] := by decide +kernel

theorem legacy : scan [255,2,65,0,0,0] .little (.macinfo 9) =
    some [⟨0,5,⟨none,some 9,[]⟩,[.extension 255 [.unsigned 2,.bytes [65]]]⟩,
          ⟨5,6,⟨none,some 9,[]⟩,[]⟩] := by decide +kernel

theorem domains :
    scan [0,5,1, 8,1,0,0,0,1,0,0,0,0, 12,2,129,1, 10,0,0,0,0,0,0,0,1, 0] .big =
      some [⟨0,27,⟨some .dwarf64,none,[]⟩,
        [.define 1 (.supplementary 4294967296), .undefine 2 (.indexed 129), .includeUnit true 1]⟩] :=
  by decide +kernel

theorem reservedFlag : scan [5,0,8,0] = none := by decide +kernel
theorem reservedCode : scan [5,0,4,1,13,0,0] = none := by decide +kernel
theorem invalidForm : scan [5,0,4,1,224,1,1,0] = none := by decide +kernel
theorem wrongSchema : scan [5,0,4,1,1,2,8,15,0] = none := by decide +kernel
theorem repeated : scan [5,0,4,2,224,0,224,0,0] = none := by decide +kernel
theorem shortBlock : scan (schema ++ [224,1,4,1,2,0]) = none := by decide +kernel
theorem noTable : scan [5,0,0,3,0,1,0] = none := by decide +kernel
theorem unknown : scan [5,0,0,224,0] = none := by decide +kernel
theorem noEnd : scan [5,0,0,1,0,65,0] = none := by decide +kernel
theorem partialSection : scan [5,0,0,0,5,0,0] = none := by decide +kernel

end Silmaril.Dwarf.Macros.Checks
