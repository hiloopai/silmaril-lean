module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.CUnion.Defs
import Silmaril.Prelude.CUnion.Derive
import Silmaril.Prelude.ByteStruct.Derive

@[expose] public section

namespace Silmaril.Formats.Zip

@[c_struct packed]
structure LocalHeader where
  signature : UInt32
  versionNeeded : UInt16
  flags : UInt16
  method : UInt16
  modTime : UInt16
  modDate : UInt16
  crc32 : UInt32
  compressedSize : UInt32
  uncompressedSize : UInt32
  nameLength : UInt16
  extraLength : UInt16
  deriving Repr, DecidableEq

def LocalHeader.read? (b : ByteArray) : Option LocalHeader := do
  return {
    signature := ← LocalHeader.getter.signature.read? () b
    versionNeeded := ← LocalHeader.getter.versionNeeded.read? () b
    flags := ← LocalHeader.getter.flags.read? () b
    method := ← LocalHeader.getter.method.read? () b
    modTime := ← LocalHeader.getter.modTime.read? () b
    modDate := ← LocalHeader.getter.modDate.read? () b
    crc32 := ← LocalHeader.getter.crc32.read? () b
    compressedSize := ← LocalHeader.getter.compressedSize.read? () b
    uncompressedSize := ← LocalHeader.getter.uncompressedSize.read? () b
    nameLength := ← LocalHeader.getter.nameLength.read? () b
    extraLength := ← LocalHeader.getter.extraLength.read? () b
  }

@[c_struct packed]
structure CentralHeader where
  signature : UInt32
  versionMadeBy : UInt16
  versionNeeded : UInt16
  flags : UInt16
  method : UInt16
  modTime : UInt16
  modDate : UInt16
  crc32 : UInt32
  compressedSize : UInt32
  uncompressedSize : UInt32
  nameLength : UInt16
  extraLength : UInt16
  commentLength : UInt16
  diskStart : UInt16
  internalAttrs : UInt16
  externalAttrs : UInt32
  localOffset : UInt32
  deriving Repr, DecidableEq

def CentralHeader.read? (b : ByteArray) : Option CentralHeader := do
  return {
    signature := ← CentralHeader.getter.signature.read? () b
    versionMadeBy := ← CentralHeader.getter.versionMadeBy.read? () b
    versionNeeded := ← CentralHeader.getter.versionNeeded.read? () b
    flags := ← CentralHeader.getter.flags.read? () b
    method := ← CentralHeader.getter.method.read? () b
    modTime := ← CentralHeader.getter.modTime.read? () b
    modDate := ← CentralHeader.getter.modDate.read? () b
    crc32 := ← CentralHeader.getter.crc32.read? () b
    compressedSize := ← CentralHeader.getter.compressedSize.read? () b
    uncompressedSize := ← CentralHeader.getter.uncompressedSize.read? () b
    nameLength := ← CentralHeader.getter.nameLength.read? () b
    extraLength := ← CentralHeader.getter.extraLength.read? () b
    commentLength := ← CentralHeader.getter.commentLength.read? () b
    diskStart := ← CentralHeader.getter.diskStart.read? () b
    internalAttrs := ← CentralHeader.getter.internalAttrs.read? () b
    externalAttrs := ← CentralHeader.getter.externalAttrs.read? () b
    localOffset := ← CentralHeader.getter.localOffset.read? () b
  }

@[c_struct packed]
structure EndRecord where
  signature : UInt32
  disk : UInt16
  directoryDisk : UInt16
  entriesHere : UInt16
  entries : UInt16
  directorySize : UInt32
  directoryOffset : UInt32
  commentLength : UInt16
  deriving Repr, DecidableEq

def EndRecord.read? (b : ByteArray) : Option EndRecord := do
  return {
    signature := ← EndRecord.getter.signature.read? () b
    disk := ← EndRecord.getter.disk.read? () b
    directoryDisk := ← EndRecord.getter.directoryDisk.read? () b
    entriesHere := ← EndRecord.getter.entriesHere.read? () b
    entries := ← EndRecord.getter.entries.read? () b
    directorySize := ← EndRecord.getter.directorySize.read? () b
    directoryOffset := ← EndRecord.getter.directoryOffset.read? () b
    commentLength := ← EndRecord.getter.commentLength.read? () b
  }

@[c_struct packed]
structure End64 where
  signature : UInt32
  recordSize : UInt64
  versionMadeBy : UInt16
  versionNeeded : UInt16
  disk : UInt32
  directoryDisk : UInt32
  entriesHere : UInt64
  entries : UInt64
  directorySize : UInt64
  directoryOffset : UInt64
  deriving Repr, DecidableEq

def End64.read? (b : ByteArray) : Option End64 := do
  return {
    signature := ← End64.getter.signature.read? () b
    recordSize := ← End64.getter.recordSize.read? () b
    versionMadeBy := ← End64.getter.versionMadeBy.read? () b
    versionNeeded := ← End64.getter.versionNeeded.read? () b
    disk := ← End64.getter.disk.read? () b
    directoryDisk := ← End64.getter.directoryDisk.read? () b
    entriesHere := ← End64.getter.entriesHere.read? () b
    entries := ← End64.getter.entries.read? () b
    directorySize := ← End64.getter.directorySize.read? () b
    directoryOffset := ← End64.getter.directoryOffset.read? () b
  }

@[c_struct packed]
structure Locator64 where
  signature : UInt32
  disk : UInt32
  endOffset : UInt64
  disks : UInt32
  deriving Repr, DecidableEq

def Locator64.read? (b : ByteArray) : Option Locator64 := do
  return {
    signature := ← Locator64.getter.signature.read? () b
    disk := ← Locator64.getter.disk.read? () b
    endOffset := ← Locator64.getter.endOffset.read? () b
    disks := ← Locator64.getter.disks.read? () b
  }

@[c_struct packed]
structure ExtraHeader where
  id : UInt16
  length : UInt16
  deriving Repr, DecidableEq

def ExtraHeader.read? (b : ByteArray) : Option ExtraHeader := do
  return {
    id := ← ExtraHeader.getter.id.read? () b
    length := ← ExtraHeader.getter.length.read? () b
  }

@[c_struct packed]
structure SectorHeader64 where
  id : UInt16
  length : UInt32
  deriving Repr, DecidableEq

def SectorHeader64.read? (b : ByteArray) : Option SectorHeader64 := do
  return {
    id := ← SectorHeader64.getter.id.read? () b
    length := ← SectorHeader64.getter.length.read? () b
  }

@[c_struct packed]
structure DigitalSignature where
  signature : UInt32
  length : UInt16
  deriving Repr, DecidableEq

def DigitalSignature.read? (b : ByteArray) : Option DigitalSignature := do
  return {
    signature := ← DigitalSignature.getter.signature.read? () b
    length := ← DigitalSignature.getter.length.read? () b
  }

@[c_struct packed]
structure ArchiveExtraHeader where
  signature : UInt32
  length : UInt32
  deriving Repr, DecidableEq

def ArchiveExtraHeader.read? (b : ByteArray) : Option ArchiveExtraHeader := do
  return {
    signature := ← ArchiveExtraHeader.getter.signature.read? () b
    length := ← ArchiveExtraHeader.getter.length.read? () b
  }

@[c_struct packed]
structure Sizes64 where
  uncompressedSize : UInt64
  compressedSize : UInt64
  deriving Repr, DecidableEq

def Sizes64.read? (b : ByteArray) : Option Sizes64 := do
  return {
    uncompressedSize := ← Sizes64.getter.uncompressedSize.read? () b
    compressedSize := ← Sizes64.getter.compressedSize.read? () b
  }

@[c_struct packed]
structure Descriptor32 where
  crc32 : UInt32
  compressedSize : UInt32
  uncompressedSize : UInt32
  deriving Repr, DecidableEq

def Descriptor32.read? (b : ByteArray) : Option Descriptor32 := do
  return {
    crc32 := ← Descriptor32.getter.crc32.read? () b
    compressedSize := ← Descriptor32.getter.compressedSize.read? () b
    uncompressedSize := ← Descriptor32.getter.uncompressedSize.read? () b
  }

@[c_struct packed]
structure Descriptor64 where
  crc32 : UInt32
  compressedSize : UInt64
  uncompressedSize : UInt64
  deriving Repr, DecidableEq

def Descriptor64.read? (b : ByteArray) : Option Descriptor64 := do
  return {
    crc32 := ← Descriptor64.getter.crc32.read? () b
    compressedSize := ← Descriptor64.getter.compressedSize.read? () b
    uncompressedSize := ← Descriptor64.getter.uncompressedSize.read? () b
  }

@[c_struct packed]
structure SignedDescriptor32 where
  signature : UInt32
  crc32 : UInt32
  compressedSize : UInt32
  uncompressedSize : UInt32
  deriving Repr, DecidableEq

def SignedDescriptor32.read? (b : ByteArray) : Option SignedDescriptor32 := do
  return {
    signature := ← SignedDescriptor32.getter.signature.read? () b
    crc32 := ← SignedDescriptor32.getter.crc32.read? () b
    compressedSize := ← SignedDescriptor32.getter.compressedSize.read? () b
    uncompressedSize := ← SignedDescriptor32.getter.uncompressedSize.read? () b
  }

@[c_struct packed]
structure SignedDescriptor64 where
  signature : UInt32
  crc32 : UInt32
  compressedSize : UInt64
  uncompressedSize : UInt64
  deriving Repr, DecidableEq

def SignedDescriptor64.read? (b : ByteArray) : Option SignedDescriptor64 := do
  return {
    signature := ← SignedDescriptor64.getter.signature.read? () b
    crc32 := ← SignedDescriptor64.getter.crc32.read? () b
    compressedSize := ← SignedDescriptor64.getter.compressedSize.read? () b
    uncompressedSize := ← SignedDescriptor64.getter.uncompressedSize.read? () b
  }

@[c_struct packed]
structure UnicodeHeader where
  version : UInt8
  crc32 : UInt32
  deriving Repr, DecidableEq

def UnicodeHeader.read? (b : ByteArray) : Option UnicodeHeader := do
  return {
    version := ← UnicodeHeader.getter.version.read? () b
    crc32 := ← UnicodeHeader.getter.crc32.read? () b
  }

@[c_struct packed]
structure NtfsTimes where
  modified : UInt64
  accessed : UInt64
  created : UInt64
  deriving Repr, DecidableEq

def NtfsTimes.read? (b : ByteArray) : Option NtfsTimes := do
  return {
    modified := ← NtfsTimes.getter.modified.read? () b
    accessed := ← NtfsTimes.getter.accessed.read? () b
    created := ← NtfsTimes.getter.created.read? () b
  }

@[c_union]
inductive Descriptor where
  | bare32 (value : Descriptor32)
  | bare64 (value : Descriptor64)
  | signed32 (value : SignedDescriptor32)
  | signed64 (value : SignedDescriptor64)
  deriving Repr, DecidableEq

def Descriptor.bytes : Descriptor → ByteArray
  | .bare32 x => Blob.bytes x
  | .bare64 x => Blob.bytes x
  | .signed32 x => Blob.bytes x
  | .signed64 x => Blob.bytes x

def Descriptor.values : Descriptor → UInt32 × UInt64 × UInt64
  | .bare32 x => (x.crc32, x.compressedSize.toUInt64, x.uncompressedSize.toUInt64)
  | .bare64 x => (x.crc32, x.compressedSize, x.uncompressedSize)
  | .signed32 x => (x.crc32, x.compressedSize.toUInt64, x.uncompressedSize.toUInt64)
  | .signed64 x => (x.crc32, x.compressedSize, x.uncompressedSize)

def Descriptor.read? (wide : Bool) (b : ByteArray) : Option Descriptor := do
  match wide, b.size with
  | false, 12 => return .bare32 (← Descriptor32.read? b)
  | true, 20 => return .bare64 (← Descriptor64.read? b)
  | false, 16 =>
    let x ← SignedDescriptor32.read? b
    guard (x.signature == 0x08074b50)
    return .signed32 x
  | true, 24 =>
    let x ← SignedDescriptor64.read? b
    guard (x.signature == 0x08074b50)
    return .signed64 x
  | _, _ => none

end Silmaril.Formats.Zip
