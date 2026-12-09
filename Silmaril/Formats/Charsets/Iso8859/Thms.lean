module

public import Silmaril.Formats.Charsets.Iso8859.Defs
public import Silmaril.Formats.Charsets.Core.Thms
import Silmaril.Proofs.Formats.Charsets.Iso8859.Basic

/-!
# ISO/IEC 8859: coverage

* Bytes `00..9F` decode to `U+0000..U+009F` in every part (`decodeByte_of_lt`): NUL, the C0
  controls, ASCII and the C1 controls.
* Exactly parts 3, 6, 7, 8 and 11 leave bytes unassigned, and `undefinedBytes_table` lists them.
  The other ten parts decode every byte list (`isTotal_table`).
* No part assigns a character twice (`isInjective_table`), so each decodes uniquely.
* ISO/IEC 8859-1 is the identity on code points (`codes_p1`, `isLatin1Permutation_p1`), and 8859-15 replaces exactly eight
  of its characters (`differingBytes_p1_p15`).

The coverage facts are kernel computations over the generated tables (`decide +kernel`).
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Iso8859

open Silmaril.Formats.Charsets

theorem ofNumber?_number : ∀ p ∈ Part.all, Part.ofNumber? p.number = some p := by decide

theorem ofNumber?_twelve : Part.ofNumber? 12 = none := by decide

theorem decodeByte_of_lt (p : Part) {b : UInt8} (h : b < 0xA0) :
    decodeByte p b = some (Char.ofNat b.toNat) :=
  Proofs.Formats.Charsets.Iso8859.decodeByte_of_lt p h

theorem undefinedBytes_table :
    Part.all.map (fun p => (p.number, (table p).undefinedBytes)) =
      [(1, []), (2, []), (3, [0xA5, 0xAE, 0xBE, 0xC3, 0xD0, 0xE3, 0xF0]), (4, []), (5, []),
       (6, [0xA1, 0xA2, 0xA3, 0xA5, 0xA6, 0xA7, 0xA8, 0xA9, 0xAA, 0xAB, 0xAE, 0xAF, 0xB0, 0xB1,
            0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7, 0xB8, 0xB9, 0xBA, 0xBC, 0xBD, 0xBE, 0xC0, 0xDB,
            0xDC, 0xDD, 0xDE, 0xDF, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC,
            0xFD, 0xFE, 0xFF]),
       (7, [0xAE, 0xD2, 0xFF]),
       (8, [0xA1, 0xBF, 0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7, 0xC8, 0xC9, 0xCA, 0xCB,
            0xCC, 0xCD, 0xCE, 0xCF, 0xD0, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9,
            0xDA, 0xDB, 0xDC, 0xDD, 0xDE, 0xFB, 0xFC, 0xFF]),
       (9, []), (10, []), (11, [0xDB, 0xDC, 0xDD, 0xDE, 0xFC, 0xFD, 0xFE, 0xFF]), (13, []),
       (14, []), (15, []), (16, [])] := by
  decide +kernel

theorem isTotal_table :
    ∀ p ∈ [Part.p1, .p2, .p4, .p5, .p9, .p10, .p13, .p14, .p15, .p16], (table p).isTotal := by
  decide +kernel

theorem isInjective_table : ∀ p ∈ Part.all, (table p).isInjective := by
  decide +kernel

theorem codes_p1 : (table .p1).codes.toList = List.range 256 := by decide +kernel

theorem isLatin1Permutation_p1 : (table .p1).isLatin1Permutation := by decide +kernel

theorem differingBytes_p1_p15 :
    (table .p1).differingBytes (table .p15) = [0xA4, 0xA6, 0xA8, 0xB4, 0xB8, 0xBC, 0xBD, 0xBE] := by
  decide +kernel

end Silmaril.Formats.Charsets.Iso8859

end
