module

public import Silmaril.Formats.Tar.Defs
public import Silmaril.Formats.Tar.Wire.Pax
public import Silmaril.Formats.Tar.Wire.Records

@[expose] public section

namespace Silmaril.Formats.Tar.Wire

def block? (bytes : ByteArray) : Option RawBlock :=
  ByteStruct.decode? RawBlock bytes

def member? {n : Nat} (b : RawBlock) (layout : CLayout.Layout n) (i : Fin n) :
    Option (Blob.FixedBytes (layout.member i).size) :=
  ByteStruct.project? _ (layout.row i).span b.data

inductive Signature where
  | v7 | ustar | gnu | paxExtended | paxGlobal | star
  deriving DecidableEq, Repr

def signature? (b : RawBlock) : Option Signature := do
  let magic ← Ustar.getter.magic.read? () b.data
  let version ← Ustar.getter.version.read? () b.data
  let flag ← V7.getter.typeflag.read? () b.data
  let m := magic.data.data.toList
  let v := version.data.data.toList
  if m == ustarMagic && v == ustarVersion then
    let marker ← member? b StarIn.defaultLayout StarIn.field.xmagic
    if marker.data.data.toList == [0x74, 0x61, 0x72, 0] then return .star
    match TypeFlag.ofByte flag with
    | .paxExtended => return .paxExtended
    | .paxGlobal => return .paxGlobal
    | _ => return .ustar
  else if isUstarMagic m v then return .gnu
  else if (b.data.data.toList.drop V7.defaultLayout.size).all (· == 0) then return .v7
  else none

def storedChecksum? (b : RawBlock) : Option Nat := do
  let field ← V7.getter.chksum.read? () b.data
  let bytes := field.data.data.toList
  guard (bytes.all fun c => isOctalDigit c || isPadByte c)
  decodeOctal bytes

structure Header where
  block : RawBlock
  signature : Signature
  signature_eq : signature? block = some signature
  checksum : storedChecksum? block = some (headerChecksum block.data.data.toList)

def header? (bytes : ByteArray) : Option Header := do
  let b ← block? bytes
  match h : signature? b with
  | none => none
  | some sig =>
    if ok : storedChecksum? b = some (headerChecksum b.data.data.toList) then
      some ⟨b, sig, h, ok⟩
    else none

def Header.mode? (h : Header) : Option Nat := do
  let field ← V7.getter.mode.read? () h.block.data
  decodeOctal field.data.data.toList

inductive SparseSlot where
  | oldGNU (index : Fin 4)
  | star (index : Fin 4)
  | extension (index : Fin 21)

def SparseSlot.span (s : SparseSlot) : Span :=
  let (base, i) := match s with
    | .oldGNU j => (OldGNU.defaultLayout.offset OldGNU.field.sp, j.val)
    | .star j => (StarIn.defaultLayout.offset StarIn.field.sp, j.val)
    | .extension j => (SparseHeader.defaultLayout.offset SparseHeader.field.sp, j.val)
  ⟨base + i * Sparse.defaultLayout.size, Sparse.defaultLayout.size⟩

def SparseSlot.read? (s : SparseSlot) (b : RawBlock) : Option Sparse := do
  let bytes ← Blob.segment? s.span b.data
  return ⟨← Sparse.getter.offset.read? () bytes, ← Sparse.getter.numbytes.read? () bytes⟩

def Sparse.extent? (s : Sparse) : Option (Nat × Nat) := do
  return (← decodeOctal s.offset.data.data.toList, ← decodeOctal s.numbytes.data.data.toList)

end Silmaril.Formats.Tar.Wire
