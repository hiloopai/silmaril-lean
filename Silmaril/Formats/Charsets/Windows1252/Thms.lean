module

public import Silmaril.Formats.Charsets.Windows1252.Defs
public import Silmaril.Formats.Charsets.Iso8859.Defs
public import Silmaril.Formats.Charsets.Core.Thms

/-!
# windows-1252: coverage and the differences between its profiles

Kernel computations over the generated tables (`decide +kernel`):

* Microsoft's table leaves exactly `81 8D 8F 90 9D` unassigned (`undefinedBytes_microsoft`); the
  WHATWG table is total (`isTotal_whatwg`), and the two differ exactly there
  (`differingBytes_microsoft_whatwg`), where WHATWG decodes the C1 controls (`whatwg_c1`).
* Both are injective (`isInjective_microsoft`, `isInjective_whatwg`).
* The WHATWG table differs from ISO/IEC 8859-1 on the 27 bytes of `80..9F` that carry graphic
  characters (`differingBytes_latin1_whatwg`).
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Windows1252

open Silmaril.Formats.Charsets

theorem undefinedBytes_microsoft : microsoft.undefinedBytes = [0x81, 0x8D, 0x8F, 0x90, 0x9D] := by
  decide +kernel

theorem isTotal_whatwg : whatwg.isTotal := by decide +kernel

theorem isInjective_microsoft : microsoft.isInjective := by decide +kernel

theorem isInjective_whatwg : whatwg.isInjective := by decide +kernel

theorem differingBytes_microsoft_whatwg :
    microsoft.differingBytes whatwg = [0x81, 0x8D, 0x8F, 0x90, 0x9D] := by decide +kernel

theorem whatwg_c1 : ∀ b ∈ ([0x81, 0x8D, 0x8F, 0x90, 0x9D] : List UInt8),
    whatwg.decodeByte b = some (Char.ofNat b.toNat) := by decide +kernel

theorem differingBytes_latin1_whatwg :
    (Iso8859.table .p1).differingBytes whatwg =
      [0x80, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A, 0x8B, 0x8C, 0x8E,
       0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9A, 0x9B, 0x9C, 0x9E, 0x9F] := by
  decide +kernel

end Silmaril.Formats.Charsets.Windows1252

end
