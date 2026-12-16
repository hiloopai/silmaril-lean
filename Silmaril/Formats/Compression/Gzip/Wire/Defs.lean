module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Formats.Compression.GzipHeader.Defs
import Silmaril.Prelude.ByteStruct.Derive

@[expose] public section

namespace Silmaril.Formats.Compression.Gzip.Wire

@[c_struct packed]
structure FixedHeader where
  id1 : UInt8
  id2 : UInt8
  method : UInt8
  flags : UInt8
  mtime : UInt32
  xfl : UInt8
  os : UInt8
  deriving Repr, DecidableEq

def FixedHeader.read? (b : ByteArray) : Option FixedHeader := do
  return {
    id1 := ← FixedHeader.getter.id1.read? () b
    id2 := ← FixedHeader.getter.id2.read? () b
    method := ← FixedHeader.getter.method.read? () b
    flags := ← FixedHeader.getter.flags.read? () b
    mtime := ← FixedHeader.getter.mtime.read? () b
    xfl := ← FixedHeader.getter.xfl.read? () b
    os := ← FixedHeader.getter.os.read? () b
  }

@[c_struct packed]
structure ExtraHeader where
  si1 : UInt8
  si2 : UInt8
  length : UInt16
  deriving Repr, DecidableEq

def ExtraHeader.read? (b : ByteArray) : Option ExtraHeader := do
  return {
    si1 := ← ExtraHeader.getter.si1.read? () b
    si2 := ← ExtraHeader.getter.si2.read? () b
    length := ← ExtraHeader.getter.length.read? () b
  }

@[c_struct packed]
structure Trailer where
  crc32 : UInt32
  isize : UInt32
  deriving Repr, DecidableEq

def Trailer.read? (b : ByteArray) : Option Trailer := do
  return {
    crc32 := ← Trailer.getter.crc32.read? () b
    isize := ← Trailer.getter.isize.read? () b
  }

structure Subfield where
  header : ExtraHeader
  data : ByteArray

def subfields? (bytes : List UInt8) : Option (List Subfield) := do
  let fields ← GzipHeader.parseSubfields bytes
  return fields.map fun (a, b, data) => ⟨⟨a, b, data.length.toUInt16⟩, ⟨data.toArray⟩⟩

structure Member (extent : Nat) where
  fixed : FixedHeader
  header : GzipHeader.Header
  xlen : Option UInt16
  hcrc : Option UInt16
  payload : Span
  trailer : Trailer
  endsAt : payload.stop + 8 = extent

def member? (b : ByteArray) (compressedSize : Nat) : Option (Member b.size) := do
  guard (10 + compressedSize + 8 ≤ b.size)
  let payload : Span := ⟨b.size - 8 - compressedSize, compressedSize⟩
  let raw ← Blob.segment? ⟨0, payload.start⟩ b
  let fixed ← FixedHeader.read? raw
  let (header, []) ← GzipHeader.parseHeader raw.data.toList | none
  let xlen := header.extra.map fun data => data.length.toUInt16
  let hcrc ← if header.hcrc then
      some <$> ByteStruct.decode? UInt16 (raw.extract (raw.size - 2) raw.size)
    else pure none
  let trailer ← Trailer.read? (← Blob.segment? ⟨payload.stop, 8⟩ b)
  if h : payload.stop + 8 = b.size then
    return ⟨fixed, header, xlen, hcrc, payload, trailer, h⟩
  else none

end Silmaril.Formats.Compression.Gzip.Wire
