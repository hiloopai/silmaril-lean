module

public import Silmaril.Formats.Zip.Records

@[expose] public section

namespace Silmaril.Formats.Zip

abbrev Reader := ReaderT ByteArray (StateT Nat Option)

namespace Reader

def take (n : Nat) : Reader ByteArray := do
  let p ← get
  let bytes ← liftM (Blob.segment? ⟨p, n⟩ (← read))
  set (p + n)
  return bytes

def fixed {T : Type} [Blob.Image T] [Blob.Sized T]
    (decode : ByteArray → Option T) : Reader T := do
  liftM (decode (← take (Blob.width T)))

def u8 : Reader UInt8 := fixed (ByteStruct.decode? UInt8)
def u32 : Reader UInt32 := fixed (ByteStruct.decode? UInt32)
def u64 : Reader UInt64 := fixed (ByteStruct.decode? UInt64)

def exact {T : Type} (r : Reader T) (b : ByteArray) : Option T := do
  let (v, p) ← r b 0
  guard (p == b.size)
  return v

end Reader

structure Extra where
  header : ExtraHeader
  data : ByteArray

def extras? (b : ByteArray) : Option (Array Extra) := Reader.exact (do
  let mut xs := #[]
  for _ in [:b.size / 4] do
    if (← get) == b.size then break
    let h ← Reader.fixed ExtraHeader.read?
    xs := xs.push ⟨h, ← Reader.take h.length.toNat⟩
  return xs) b

structure Extension64 where
  header : SectorHeader64
  data : ByteArray

def extensions64? (b : ByteArray) : Option (Array Extension64) := Reader.exact (do
  let mut xs := #[]
  for _ in [:b.size / 6] do
    if (← get) == b.size then break
    let h ← Reader.fixed SectorHeader64.read?
    xs := xs.push ⟨h, ← Reader.take h.length.toNat⟩
  return xs) b

structure Timestamps where
  flags : UInt8
  modified : Option UInt32
  accessed : Option UInt32
  created : Option UInt32

def Extra.timestamps? (x : Extra) (central : Bool) : Option Timestamps := do
  guard (x.header.id == 0x5455)
  Reader.exact (do
    let flags ← Reader.u8
    guard (flags &&& 0xf8 == 0)
    let time := fun (enabled : Bool) => if enabled then some <$> Reader.u32 else pure none
    return ⟨flags, ← time (flags &&& 1 != 0),
      ← time (!central && flags &&& 2 != 0), ← time (!central && flags &&& 4 != 0)⟩) x.data

def Extra.unicode? (x : Extra) : Option (UnicodeHeader × ByteArray) := do
  guard (x.header.id == 0x7075 || x.header.id == 0x6375)
  let h ← UnicodeHeader.read? x.data
  guard (h.version == 1)
  return (h, x.data.extract 5 x.data.size)

def Extra.unixIds? (x : Extra) : Option (ByteArray × ByteArray) := do
  guard (x.header.id == 0x7875)
  Reader.exact (do
    guard ((← Reader.u8) == 1)
    let uid ← Reader.take (← Reader.u8).toNat
    let gid ← Reader.take (← Reader.u8).toNat
    guard (uid.size > 0 && gid.size > 0)
    return (uid, gid)) x.data

def Extra.ntfs? (x : Extra) : Option (UInt32 × Array Extra) := do
  guard (x.header.id == 0x000a)
  let (reserved, p) ← Reader.u32 x.data 0
  return (reserved, ← extras? (x.data.extract p x.data.size))

def ntfsTimes? (attr : Extra) : Option NtfsTimes := do
  guard (attr.header.id == 1)
  Reader.exact (Reader.fixed NtfsTimes.read?) attr.data

def zip64Data? (xs : Array Extra) (required : Bool) : Option ByteArray :=
  match required, (xs.filter fun x => x.header.id == 1).toList with
  | false, [] => some {}
  | true, [x] => some x.data
  | _, _ => none

structure Resolved where
  sizes : Sizes64
  localOffset : UInt64
  diskStart : UInt32

def CentralHeader.wideSizes (h : CentralHeader) : Bool :=
  h.uncompressedSize == 0xffffffff || h.compressedSize == 0xffffffff

def CentralHeader.resolve? (h : CentralHeader) (xs : Array Extra) : Option Resolved := do
  let needed := h.wideSizes || h.localOffset == 0xffffffff || h.diskStart == 0xffff
  let data ← zip64Data? xs needed
  let wide := fun (v : UInt32) => if v == 0xffffffff then Reader.u64 else pure v.toUInt64
  Reader.exact (do
    let u ← wide h.uncompressedSize
    let c ← wide h.compressedSize
    let offset ← wide h.localOffset
    let disk ← if h.diskStart == 0xffff then Reader.u32 else pure h.diskStart.toUInt32
    return ⟨⟨u, c⟩, offset, disk⟩) data

def LocalHeader.resolve? (h : LocalHeader) (xs : Array Extra) : Option Sizes64 := do
  let wide := h.compressedSize == 0xffffffff
  guard (wide == (h.uncompressedSize == 0xffffffff))
  let data ← zip64Data? xs wide
  if wide then Reader.exact (Reader.fixed Sizes64.read?) data
  else return ⟨h.uncompressedSize.toUInt64, h.compressedSize.toUInt64⟩

end Silmaril.Formats.Zip
