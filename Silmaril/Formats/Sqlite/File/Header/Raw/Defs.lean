module

public import Silmaril.Formats.Sqlite.File.Header.Defs
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # The SQLite database header before validation

The backing bytes are shared by all field projections. No slot, including
magic, payload fractions or expansion space, is reconstructed from constants.
See [SQLite §1.3](https://www.sqlite.org/fileformat.html#the_database_header).
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header

structure Raw where
  bytes : Bytes
  size : bytes.length = 100
  deriving DecidableEq

namespace Raw

universe u

/-- Fields in the on-disk layout, including the two opaque byte strings. -/
inductive Field where
  | magic | pageSize | writeVersion | readVersion | reserved
  | maxPayload | minPayload | leafPayload | changeCounter | pageCount
  | freelistTrunk | freelistCount | schemaCookie | schemaFormat | cacheSize
  | largestRoot | encoding | userVersion | incrementalVacuum | applicationId
  | expansion | versionValidFor | sqliteVersion
  deriving DecidableEq, Repr

/-- Zero-based offset and exact width in bytes. -/
def Field.layout : Field → Nat × Nat
  | .magic => (0, 16)
  | .pageSize => (16, 2)
  | .writeVersion => (18, 1)
  | .readVersion => (19, 1)
  | .reserved => (20, 1)
  | .maxPayload => (21, 1)
  | .minPayload => (22, 1)
  | .leafPayload => (23, 1)
  | .changeCounter => (24, 4)
  | .pageCount => (28, 4)
  | .freelistTrunk => (32, 4)
  | .freelistCount => (36, 4)
  | .schemaCookie => (40, 4)
  | .schemaFormat => (44, 4)
  | .cacheSize => (48, 4)
  | .largestRoot => (52, 4)
  | .encoding => (56, 4)
  | .userVersion => (60, 4)
  | .incrementalVacuum => (64, 4)
  | .applicationId => (68, 4)
  | .expansion => (72, 20)
  | .versionValidFor => (92, 4)
  | .sqliteVersion => (96, 4)

def Field.offset (f : Field) : Nat := f.layout.1
def Field.width (f : Field) : Nat := f.layout.2

theorem Field.fits (f : Field) : f.offset + f.width ≤ 100 := by
  cases f <;> decide

def encode (h : Raw) : ByteArray := h.bytes.data

def slot (h : Raw) (f : Field) : Vector UInt8 f.width :=
  Vector.ofFn fun i => h.encode[f.offset + i.val]'(by
    have hs : h.encode.size = 100 := h.size
    have := f.fits
    omega)

/-- Unsigned wire value, before sentinel, signed or Boolean interpretation. -/
def value (h : Raw) (f : Field) : Nat := KBytes.leVal (h.slot f).toList.reverse

/-- Accept exactly 100 bytes, including malformed headers. -/
def decode? (b : ByteArray) : Option Raw :=
  if h : b.size = 100 then some ⟨⟨b⟩, h⟩ else none

def toNat (h : Raw) : Nat := KBytes.leVal h.bytes.toList.reverse

/-- Big-endian, left padded with zeros to 100 bytes. Reject overflow. -/
def ofNat? (n : Nat) : Option Raw :=
  if n < 256^100 then decode? (KBytes.unpack 100 n).reverse.toByteArray else none

/-- Read the prefix only. A short extent or a hole in the prefix fails. -/
def read? {V : Type u} [View.Ops V] (v : V) : Option Raw := do
  if View.extent v < 100 then none else
    decode? (← (List.range 100).mapM (View.byte? v)).toByteArray

/-- Successful exact prefix observation, without assuming a dense backend. -/
def Observed {V : Type u} [View.Ops V] (v : V) (h : Raw) : Prop :=
  100 ≤ View.extent v ∧ ∀ i, i < 100 → View.byte? v i = h.encode[i]?

/-- Existing admission and interpretation, including the 65536 sentinel. -/
def project? (h : Raw) : Option Header := parseHeader? h.bytes

/-- Retain the original even when the interpretation forgets information,
such as the magnitude of a nonzero incremental-vacuum flag. -/
structure Validated where
  raw : Raw
  header : Header
  accepted : raw.project? = some header

def validate? (h : Raw) : Option Validated :=
  match e : h.project? with
  | none => none
  | some header => some ⟨h, header, e⟩

end Raw
end Silmaril.Formats.Sqlite.File.Header
