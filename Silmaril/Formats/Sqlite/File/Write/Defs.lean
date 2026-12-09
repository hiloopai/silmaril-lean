module

public import Silmaril.Formats.Sqlite.File.Defs

/-! Big-endian fields and a database header for packed UTF-8 images. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Write

def be (width value : Nat) : List UInt8 :=
  (List.range width).map fun index => UInt8.ofNat (value / 256 ^ (width - 1 - index))

@[simp] theorem be_length (width value : Nat) : (be width value).length = width := by
  simp [be]

def pageSize : Nat := 512

/-- Header words carried across a logical image round trip. Counter advancement
and schema invalidation belong to the caller that publishes an edit. -/
structure Metadata where
  changeCounter : UInt32 := 1
  schemaCookie : UInt32 := 1
  userVersion : UInt32 := 0
  applicationId : UInt32 := 0
  sqliteVersion : UInt32 := 0
  deriving DecidableEq, Repr

/-- Format 4, rollback mode, no reserved bytes, freelist or auto-vacuum. -/
def headerFor (pages : Nat) (metadata : Metadata) : List UInt8 :=
  headerMagic ++ be 2 pageSize ++ [1, 1, 0, 64, 32, 32] ++
    [metadata.changeCounter.toNat, pages, 0, 0, metadata.schemaCookie.toNat, 4, 0, 0, 1,
      metadata.userVersion.toNat, 0, metadata.applicationId.toNat].flatMap (be 4) ++
    List.replicate 20 0 ++ be 4 metadata.changeCounter.toNat ++ be 4 metadata.sqliteVersion.toNat

/-- The original two-page sample header. -/
def header : List UInt8 := headerFor 2 {}

theorem header_length : header.length = 100 := rfl

end Silmaril.Formats.Sqlite.File.Write
