module

public import Silmaril.Formats.Charsets.Ebcdic.Defs
public import Silmaril.Formats.Charsets.Iso8859.Defs
public import Silmaril.Formats.Charsets.Core.Thms
public import Silmaril.Formats.Charsets.Iso8859.Thms

/-!
# EBCDIC code pages: coverage, variants and byte renamings

Kernel computations over the generated tables (`decide +kernel`):

* Every page decodes every byte, injectively (`isTotal_table`, `isInjective_table`); NUL is `00`
  and the CDRA controls `15` (NEL) and `25` (LF) are the same in every page (`controls`), as are
  the digits `F0..F9` and the space `40` (`invariants`).
* The eleven core pages are permutations of ISO/IEC 8859-1 (`isLatin1Permutation_core`; the
  euro pages are not), so `toLatin1` is total on them (`toLatin1_isSome`), `ofLatin1` undoes it
  (`ofLatin1_of_toLatin1`), and `latin1Perm` is the permutation of `UInt8`.
* Each euro update differs from its base page at exactly one byte, where `¤` becomes `€`
  (`euro_differingBytes`, `euro_sign`).
* IBM037 and IBM1047 differ at six bytes, IBM037 and IBM500 at seven
  (`differingBytes_037_1047`, `differingBytes_037_500`).
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Ebcdic

open Silmaril.Formats.Charsets

theorem isTotal_table : ∀ cp ∈ CodePage.all, (table cp).isTotal := by decide +kernel

theorem isInjective_table : ∀ cp ∈ CodePage.all, (table cp).isInjective := by decide +kernel

theorem controls : ∀ cp ∈ CodePage.all,
    decodeByte cp 0x00 = some '\x00' ∧ decodeByte cp 0x15 = some '\x85' ∧
      decodeByte cp 0x25 = some '\n' := by
  decide +kernel

theorem invariants : ∀ cp ∈ CodePage.all, decodeByte cp 0x40 = some ' ' ∧
    ∀ i < 10, decodeByte cp (0xF0 + i.toUInt8) = some (Char.ofNat ('0'.toNat + i)) := by
  decide +kernel

theorem isLatin1Permutation_core :
    ∀ p ∈ CorePage.all, (table p.toCodePage).isLatin1Permutation := by
  decide +kernel

theorem not_isLatin1Permutation_euro :
    ∀ p ∈ CorePage.all, ∀ e ∈ p.euro?, (table e).isLatin1Permutation = false := by
  decide +kernel

theorem euro_differingBytes :
    CorePage.all.filterMap (fun p => p.euro?.map fun e =>
      (p.toCodePage.ccsid, e.ccsid, (table p.toCodePage).differingBytes (table e))) =
      [(37, 1140, [0x9F]), (273, 1141, [0x9F]), (277, 1142, [0x5A]), (278, 1143, [0x5A]),
       (280, 1144, [0x9F]), (284, 1145, [0x9F]), (285, 1146, [0x9F]), (297, 1147, [0x9F]),
       (500, 1148, [0x9F]), (871, 1149, [0x9F])] := by
  decide +kernel

theorem euro_sign :
    decodeByte .ibm037 0x9F = some '¤' ∧ decodeByte .ibm1140 0x9F = some '€' ∧
      decodeByte .ibm277 0x5A = some '¤' ∧ decodeByte .ibm1142 0x5A = some '€' := by
  decide +kernel

theorem differingBytes_037_1047 :
    (table .ibm037).differingBytes (table .ibm1047) = [0x5F, 0xAD, 0xB0, 0xBA, 0xBB, 0xBD] := by
  decide +kernel

theorem differingBytes_037_500 :
    (table .ibm037).differingBytes (table .ibm500) = [0x4A, 0x4F, 0x5A, 0x5F, 0xB0, 0xBA, 0xBB] := by
  decide +kernel

/-- A core page's byte renaming to ISO/IEC 8859-1, as a permutation of `UInt8`: `toLatin1`
made total by `isLatin1Permutation_core` and the pigeonhole principle. -/
def latin1Perm (p : CorePage) (hp : p ∈ CorePage.all) : UInt8 ≃ UInt8 :=
  SingleByte.latin1Renaming (table p.toCodePage) (Iso8859.table .p1)
    (isLatin1Permutation_core p hp) Iso8859.isLatin1Permutation_p1

theorem toLatin1_isSome (p : CorePage) (hp : p ∈ CorePage.all) (b : UInt8) :
    (toLatin1 p.toCodePage b).isSome :=
  SingleByte.transcodeByte_of_isLatin1Permutation (isLatin1Permutation_core p hp)
    Iso8859.isLatin1Permutation_p1 b

theorem ofLatin1_of_toLatin1 {cp : CodePage} {a b : UInt8} (h : toLatin1 cp a = some b) :
    ofLatin1 cp b = some a :=
  SingleByte.transcodeByte_inverse (isInjective_table cp (by cases cp <;> decide))
    (by cases cp <;> decide +kernel) h

end Silmaril.Formats.Charsets.Ebcdic

end
