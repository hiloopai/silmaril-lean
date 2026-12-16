module

public import Silmaril.Formats.Zip.Extra

@[expose] public section

namespace Silmaril.Formats.Zip

structure Tail64 where
  record : End64
  extensions : Array Extension64
  locator : Locator64

structure Tail (extent : Nat) where
  record : EndRecord
  comment : ByteArray
  wide : Option Tail64
  count : Nat
  directory : Span
  fits : directory.Fits extent

def Tail64.read? (b : ByteArray) (endPos : Nat) : Option Tail64 := do
  guard (20 ≤ endPos)
  let locPos := endPos - 20
  let (loc, _) ← Reader.fixed Locator64.read? b locPos
  guard (loc.signature == 0x07064b50 && loc.disk == 0 && loc.disks == 1)
  let (e, p) ← Reader.fixed End64.read? b loc.endOffset.toNat
  guard (e.signature == 0x06064b50 && e.disk == 0 && e.directoryDisk == 0)
  guard (e.entriesHere == e.entries && e.recordSize ≥ 44)
  let n := e.recordSize.toNat - 44
  guard (p + n == locPos)
  let extensions ← extensions64? (← Blob.segment? ⟨p, n⟩ b)
  return ⟨e, extensions, loc⟩

def EndRecord.agrees (e : EndRecord) (w : End64) : Bool :=
  let small := fun (x : UInt16) (v : Nat) => x == 0xffff || x.toNat == v
  let big := fun (x : UInt32) (v : UInt64) => x == 0xffffffff || x.toUInt64 == v
  small e.disk w.disk.toNat && small e.directoryDisk w.directoryDisk.toNat &&
    small e.entriesHere w.entriesHere.toNat && small e.entries w.entries.toNat &&
    big e.directorySize w.directorySize && big e.directoryOffset w.directoryOffset

def Tail.read? (b : ByteArray) (endPos : Nat) : Option (Tail b.size) := do
  let (e, p) ← Reader.fixed EndRecord.read? b endPos
  guard (e.signature == 0x06054b50 && p + e.commentLength.toNat == b.size)
  let comment := b.extract p b.size
  let classic : Span := ⟨e.directoryOffset.toNat, e.directorySize.toNat⟩
  let ordinary := e.disk == 0 && e.directoryDisk == 0 && e.entriesHere == e.entries &&
    e.directorySize != 0xffffffff && e.directoryOffset != 0xffffffff
  if ordinary && classic.stop == endPos then
    if h : classic.Fits b.size then return ⟨e, comment, none, e.entries.toNat, classic, h⟩
    else none
  else
    let wide ← Tail64.read? b endPos
    let w := wide.record
    guard (e.agrees w)
    let directory : Span := ⟨w.directoryOffset.toNat, w.directorySize.toNat⟩
    guard (directory.stop == wide.locator.endOffset.toNat)
    if h : directory.Fits b.size then return ⟨e, comment, some wide, w.entries.toNat, directory, h⟩
    else none

def Flags.encrypted (f : UInt16) : Bool := f &&& 0x0041 != 0
def Flags.descriptor (f : UInt16) : Bool := f &&& 0x0008 != 0
def Flags.utf8 (f : UInt16) : Bool := f &&& 0x0800 != 0
def Flags.masked (f : UInt16) : Bool := f &&& 0x2000 != 0

structure Central where
  header : CentralHeader
  name : ByteArray
  extras : Array Extra
  comment : ByteArray
  resolved : Resolved

def readCentral : Reader Central := do
  let h ← Reader.fixed CentralHeader.read?
  guard (h.signature == 0x02014b50 && !Flags.encrypted h.flags && !Flags.masked h.flags)
  let name ← Reader.take h.nameLength.toNat
  let xs ← liftM (extras? (← Reader.take h.extraLength.toNat))
  let comment ← Reader.take h.commentLength.toNat
  let resolved ← liftM (h.resolve? xs)
  guard (resolved.diskStart == 0)
  return ⟨h, name, xs, comment, resolved⟩

structure Directory where
  archiveExtra : Option (ArchiveExtraHeader × ByteArray)
  entries : Array Central
  digitalSignature : Option (DigitalSignature × ByteArray)

def Directory.read? (count : Nat) (b : ByteArray) : Option Directory := Reader.exact (do
  guard (count ≤ b.size / 46)
  let mut extra := none
  if (Reader.u32 b 0).map Prod.fst == some 0x08064b50 then
    let h ← Reader.fixed ArchiveExtraHeader.read?
    extra := some (h, ← Reader.take h.length.toNat)
  let mut entries := #[]
  for _ in [:count] do
    entries := entries.push (← readCentral)
  let mut signature := none
  if (← get) != b.size then
    let h ← Reader.fixed DigitalSignature.read?
    guard (h.signature == 0x05054b50)
    signature := some (h, ← Reader.take h.length.toNat)
  return ⟨extra, entries, signature⟩) b

structure Entry (directoryStart : Nat) where
  central : Central
  header : LocalHeader
  extras : Array Extra
  payload : Span
  descriptor : Option Descriptor
  length_eq : payload.length = central.resolved.sizes.compressedSize.toNat
  fits : payload.Fits directoryStart

def Entry.read? (b : ByteArray) (directoryStart stop : Nat) (c : Central) :
    Option (Entry directoryStart) := do
  guard (stop ≤ directoryStart && directoryStart ≤ b.size)
  let r := c.resolved
  let (h, p) ← Reader.fixed LocalHeader.read? b r.localOffset.toNat
  guard (h.signature == 0x04034b50 && h.flags == c.header.flags && h.method == c.header.method)
  let (name, q) ← Reader.take h.nameLength.toNat b p
  guard (name == c.name)
  let (extra, start) ← Reader.take h.extraLength.toNat b q
  let xs ← extras? extra
  let sizes ← h.resolve? xs
  let matchesValue := fun (v expected : UInt64) =>
    v == expected || (Flags.descriptor h.flags && v == 0)
  guard (matchesValue h.crc32.toUInt64 c.header.crc32.toUInt64 &&
    matchesValue sizes.compressedSize r.sizes.compressedSize &&
    matchesValue sizes.uncompressedSize r.sizes.uncompressedSize)
  let payload : Span := ⟨start, r.sizes.compressedSize.toNat⟩
  guard (payload.stop ≤ stop)
  let mut descriptor := none
  if Flags.descriptor h.flags then
    let n := stop - payload.stop
    guard (n ≤ 24)
    let wide := h.compressedSize == 0xffffffff || c.header.wideSizes || n == 20 || n == 24
    let d ← Descriptor.read? wide (b.extract payload.stop stop)
    guard (d.values == (c.header.crc32, r.sizes.compressedSize, r.sizes.uncompressedSize))
    descriptor := some d
  else
    guard (payload.stop == stop)
  if fits : payload.Fits directoryStart then return ⟨c, h, xs, payload, descriptor, rfl, fits⟩
  else none

structure Archive (extent : Nat) where
  tail : Tail extent
  directory : Directory
  entries : List (Entry tail.directory.start)

def archiveAt? (b : ByteArray) (endPos : Nat) : Option (Archive b.size) := do
  let tail ← Tail.read? b endPos
  let dir ← Directory.read? tail.count (← Blob.segment? tail.directory b)
  let mut stop := tail.directory.start
  let mut entries := []
  for c in dir.entries.toList.mergeSort (fun a b => a.resolved.localOffset ≥ b.resolved.localOffset) do
    let entry ← Entry.read? b tail.directory.start stop c
    entries := entry :: entries
    stop := c.resolved.localOffset.toNat
  guard (stop == 0)
  return ⟨tail, dir, entries⟩

def archive? (b : ByteArray) : Option (Archive b.size) := do
  guard (22 ≤ b.size)
  for n in [:min (b.size - 22) 65535 + 1] do
    let p := b.size - 22 - n
    if b[p]? == some 0x50 && b[p+1]? == some 0x4b &&
        b[p+2]? == some 0x05 && b[p+3]? == some 0x06 then
      if let some a := archiveAt? b p then return a
  none

end Silmaril.Formats.Zip
