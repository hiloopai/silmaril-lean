module

public import Silmaril.Formats.Charsets.UtfEbcdic.Defs
public import Silmaril.Formats.Charsets.Ebcdic.Defs

/-!
# UTF-EBCDIC: the byte maps

Kernel computations over the tables of UTR #16 (`decide +kernel`):

* Tables 2 and 3 are inverse permutations of `00..FF` (`byteToI8_i8ToByte`,
  `i8ToByte_byteToI8`).
* Table 4 is the classification `shadowFlag` of Table 3 (`shadowFlags_eq`).
* The 160 one-byte characters sit where IBM-1047 puts them, except that LF (`U+000A`) and NEL
  (`U+0085`) trade places (`single_ibm1047`, `lf_nel`). Against IBM037 they differ at five:
  LF, NEL, `[`, `]` and `^` (`single_ibm037`), so UTF-EBCDIC is not IBM037 with multibyte
  sequences added.

`UtfEbcdic.Tests` checks the round trip `decode (encodeChar c) = some c` for every scalar value
and the uniqueness of every one- and two-byte decoding, by evaluation.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.UtfEbcdic

open Silmaril.Formats.Charsets

theorem byteToI8_i8ToByte :
    Mapping.i8ToByte.toList.map (fun b => Mapping.byteToI8.getD b 0) = List.range 256 := by
  decide +kernel

theorem i8ToByte_byteToI8 :
    Mapping.byteToI8.toList.map (fun i => Mapping.i8ToByte.getD i 0) = List.range 256 := by
  decide +kernel

theorem shadowFlags_eq : Mapping.shadowFlags.toList = Mapping.byteToI8.toList.map shadowFlag := by
  decide +kernel

theorem lf_nel :
    ofI8 0x0A = 0x15 ∧ ofI8 0x85 = 0x25 ∧
      Ebcdic.decodeByte .ibm1047 0x15 = some '\x85' ∧ Ebcdic.decodeByte .ibm1047 0x25 = some '\n' := by
  decide +kernel

theorem single_ibm1047 :
    (List.range 0xA0).filter (fun i => Ebcdic.decodeByte .ibm1047 (ofI8 i) != some (Char.ofNat i)) =
      [0x0A, 0x85] := by
  decide +kernel

theorem single_ibm037 :
    (List.range 0xA0).filter (fun i => Ebcdic.decodeByte .ibm037 (ofI8 i) != some (Char.ofNat i)) =
      [0x0A, 0x5B, 0x5D, 0x5E, 0x85] := by
  decide +kernel

end Silmaril.Formats.Charsets.UtfEbcdic

end
