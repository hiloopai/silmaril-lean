module

public import Silmaril.Formats.Sqlite.File.View.Defs

/-! # SQLite database header parsing

`Header.read?` is the first generic consumer of `View.Ops`: it reads only by
bounded byte lookup/endian operations and never materializes a view.  The
existing `parseHeader? : Bytes → Option Header` remains as a compatibility
wrapper over `View.ofBytes`.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

universe u

/-- An initialized but schema-less database can retain the zero encoding
sentinel. It does not license interpreting a text payload with an encoding. -/
inductive TextEncoding where | unspecified | utf8 | utf16le | utf16be
  deriving DecidableEq, Repr

def TextEncoding.ofNat? : Nat → Option TextEncoding
  | 0 => some .unspecified | 1 => some .utf8
  | 2 => some .utf16le | 3 => some .utf16be | _ => none

structure Header where
  pageSize : Nat
  writeVersion : Nat
  readVersion : Nat
  reserved : Nat
  changeCounter : Nat
  rawPageCount : Nat
  freelistTrunk : Nat
  freelistCount : Nat
  schemaCookie : Nat
  schemaFormat : Nat
  cacheSize : Int
  largestRoot : Nat
  encoding : TextEncoding
  userVersion : Nat
  incrementalVacuum : Bool
  applicationId : Nat
  versionValidFor : Nat
  sqliteVersion : Nat
  deriving DecidableEq, Repr

/-- Bytes of each page available to b-tree content.  The storage page remains
`pageSize`; reserved bytes define a usable prefix. -/
def Header.usableSize (header : Header) : Nat := header.pageSize - header.reserved

def Header.pageCountValid (header : Header) : Bool :=
  header.rawPageCount != 0 && header.changeCounter == header.versionValidFor

def Header.autoVacuum (header : Header) : Bool := header.largestRoot != 0

def Header.writable (header : Header) : Bool := header.writeVersion == 1 || header.writeVersion == 2

def signed (width value : Nat) : Int :=
  if value < 2^(8*width-1) then value else (value : Int) - (2^(8*width) : Nat)

def headerMagic : List UInt8 := [83,81,76,105,116,101,32,102,111,114,109,97,116,32,51,0]

/-- Legal SQLite database page sizes.  512 bytes is the minimum legal page
size; 65536 is represented in the header by the 16-bit sentinel value `1`. -/
def validPageSize (size : Nat) : Bool :=
  [512,1024,2048,4096,8192,16384,32768,65536].contains size

namespace Header

/-- Generic database-header reader over any dense byte view. -/
def read? {V : Type u} [View.Ops V] (source : V) : Option Header := do
  if View.extent source < 100 then none else do
    if !(List.range 16).all (fun i => View.byte? source i == headerMagic[i]?) then none else do
      let encoded ← View.readBE? source 16 2
      let pageSize := if encoded == 1 then 65536 else encoded
      let writeVersion ← View.readBE? source 18 1
      let readVersion ← View.readBE? source 19 1
      let reserved ← View.readBE? source 20 1
      if !validPageSize pageSize || writeVersion == 0 ||
          !(readVersion == 1 || readVersion == 2) || reserved > pageSize ||
          pageSize - reserved < 480 then none else do
        if (← View.readBE? source 21 1) != 64 || (← View.readBE? source 22 1) != 32 ||
            (← View.readBE? source 23 1) != 32 then none else do
          if !(List.range 20).all (fun i => View.byte? source (72+i) == some 0) then none else do
            let schemaFormat ← View.readBE? source 44 4
            let encoding ← TextEncoding.ofNat? (← View.readBE? source 56 4)
            let largestRoot ← View.readBE? source 52 4
            let incremental ← View.readBE? source 64 4
            if schemaFormat > 4 || (encoding == .unspecified && schemaFormat != 0) ||
                (largestRoot == 0 && incremental != 0) then none else do
              pure {
                pageSize := pageSize, writeVersion := writeVersion, readVersion := readVersion,
                reserved := reserved,
                changeCounter := (← View.readBE? source 24 4),
                rawPageCount := (← View.readBE? source 28 4),
                freelistTrunk := (← View.readBE? source 32 4),
                freelistCount := (← View.readBE? source 36 4),
                schemaCookie := (← View.readBE? source 40 4), schemaFormat := schemaFormat,
                cacheSize := signed 4 (← View.readBE? source 48 4), largestRoot := largestRoot,
                encoding := encoding,
                userVersion := (← View.readBE? source 60 4), incrementalVacuum := incremental != 0,
                applicationId := (← View.readBE? source 68 4),
                versionValidFor := (← View.readBE? source 92 4),
                sqliteVersion := (← View.readBE? source 96 4) }

end Header

/-- Compatibility wrapper for byte-string header parsing. -/
def parseHeader? (source : Bytes) : Option Header :=
  Header.read? (View.ofBytes source)

@[simp] theorem parseHeader?_eq_read?_ofBytes (source : Bytes) :
    parseHeader? source = Header.read? (View.ofBytes source) := rfl

end Silmaril.Formats.Sqlite.File
