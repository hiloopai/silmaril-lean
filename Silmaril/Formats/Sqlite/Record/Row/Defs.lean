module

public import Silmaril.Formats.Sqlite.Record.Wire.Defs
public import Silmaril.Semantics.SQLite.Relational.Value.Defs
public import Silmaril.Prelude.SQLite.Views.Defs

/-! SQL storage observations and contextual whole-record spellings. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite

open SQLite.Relational (SqlValue TextEncoding)

/-- Convert a decoded storage value to the prelude's SQL observation.
NaN becomes SQL NULL here. The input value keeps its original bits. -/
def Value.toSQL : Value → SQLite.Value?
  | .null => none
  | .integer i => some (.integer i)
  | .real bits => (SQLite.Real.ofBits bits).map SQLite.Value.real
  | .text s => some (.text s)
  | .blob b => some (.blob b.data)

instance : SQLite.Image? Value := Image.ofFn Value.toSQL
instance : SQLite.Canon? Value := Canon.ofFn Value.toSQL
instance : SQLite.Image Value := Image.ofPartial Value.toSQL
instance : PartialCanon SQLite.Value Value := PartialCanon.ofFn Value.toSQL
instance : SQLite.NullableAgrees Value := ⟨fun _ _ => eq_comm⟩
instance : Blob.Image Value := Image.ofPartial SQLite.storedBlob?
instance : BlobLike? Value := PartialCanon.ofFn SQLite.storedBlob?

namespace Record

/-- A SQL result can retain arbitrary TEXT bytes in the supplied encoding. -/
def RawValue.toResult (enc : TextEncoding) : RawValue → SqlValue
  | .null => .null
  | .integer i => .integer i
  | .real bits => SqlValue.ofRealBits bits
  | .text b => .text ⟨enc, b.data⟩
  | .blob b => .blob b.data

def RawValue.blob? : RawValue → Option Blob
  | .blob b => some (Blob.ofBytes b.data)
  | _ => none

instance : Blob.Image RawValue := Image.ofPartial RawValue.blob?
instance : BlobLike? RawValue := PartialCanon.ofFn RawValue.blob?

namespace Row

def storedBlob? : SqlValue → Option Blob
  | .blob b => some (Blob.ofBytes b)
  | _ => none

instance : Blob.Image SqlValue := Image.ofPartial storedBlob?
instance : BlobLike? SqlValue := PartialCanon.ofFn storedBlob?

def raw? (data : ByteArray) : Option (Array RawValue) := decodeRaw? ⟨data⟩

def decoded? (enc : File.TextEncoding) (data : ByteArray) : Option (Array Value) :=
  decode? enc ⟨data⟩

/-- Ordered format values, as in VDBE result rows. Strict Unicode, exact REAL bits. -/
def values? (enc : File.TextEncoding) (data : ByteArray) : Option (List Value) :=
  (decoded? enc data).map Array.toList

/-- Relational result rows. TEXT keeps the supplied encoding tag and the original octets. -/
def result? (enc : TextEncoding) (data : ByteArray) : Option (List SqlValue) :=
  (raw? data).map fun xs => xs.toList.map (RawValue.toResult enc)

/-- String-based nullable prelude values. An unreadable row is an outer none. -/
def sql? (enc : File.TextEncoding) (data : ByteArray) : Option (List SQLite.Value?) :=
  (values? enc data).map (List.map Value.toSQL)

-- The wrapper allows two interpretations in the same scope.
abbrev Raw := Sources raw?
abbrev Decoded (enc : File.TextEncoding) := Sources (decoded? enc)
abbrev Values (enc : File.TextEncoding) := Sources (values? enc)
abbrev Result (enc : TextEncoding) := Sources (result? enc)
abbrev SQL (enc : File.TextEncoding) := Sources (sql? enc)

-- Explicit interpretations for existing carriers. No global list or array instances.
@[instance_reducible] def rawImage : Blob.Image (Array RawValue) := Sources.image raw?
@[instance_reducible] def decodedImage (enc : File.TextEncoding) : Blob.Image (Array Value) :=
  Sources.image (decoded? enc)
@[instance_reducible] def valuesImage (enc : File.TextEncoding) : Blob.Image (List Value) :=
  Sources.image (values? enc)
@[instance_reducible] def resultImage (enc : TextEncoding) : Blob.Image (List SqlValue) :=
  Sources.image (result? enc)
@[instance_reducible] def sqlImage (enc : File.TextEncoding) : Blob.Image (List SQLite.Value?) :=
  Sources.image (sql? enc)

end Row
end Record
end Silmaril.Formats.Sqlite
