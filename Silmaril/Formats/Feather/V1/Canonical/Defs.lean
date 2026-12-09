module

public import Silmaril.Formats.Feather.V1.Physical.Defs

@[expose] public section

/-! # Feather V1: canonical writer padding

A refinement of `V1.Physical.Wire` that adds the zero padding the pinned
writer emits. It does not change `Physical.Wire`: the Arrow 0.16.0 reader
(`LoadValues`) slices buffers without reading their padding, so files with
other padding bytes stay in `Physical.Wire`. This relation describes the
writer's output only.

Source (`feather.cc` at commit `05b0e4d30b8d6d09b071d7393d1c592573eabc6b`,
`feather.h` with `kFeatherVersion = 2`): every column buffer goes through
`WritePadded`, `WritePaddedWithOffset` or `WritePaddedBlank`. Each writes
`length` content bytes and then `PaddedLength(length) - length` bytes from
`kPaddingBytes`, a zero-initialized array (`= {0}`), so that the buffer ends
on an 8-byte boundary (`kFeatherDefaultAlignment = 8`). In `WriteArray` the
buffers and their content lengths are:

* the validity bitmap, when `null_count > 0`:
  `BytesForBits(length) = (length + 7) / 8`;
* for fixed-width types, the values: `BytesForBits(length * bit_width)`, that
  is `w * length` for byte widths and `(length + 7) / 8` for `BOOL`;
* for the binary-like types, the `length + 1` offsets of width `w`
  (`WriteBinaryArray`), then the data up to the last offset.

A CATEGORY column writes its indices and then its levels the same way. The
padding spans are the bytes from each content length up to its padded length.
They are all zero here.

Not constrained: spare bits inside the last content byte of a bitmap, the
content bytes themselves, the null slots' values, and the metadata buffer's
padding. The metadata is also written with `WritePadded`, but the relation
does not locate the end of the FlatBuffer inside it. The header padding
(bytes 4–7, from `WritePadded` of the magic) is already in `Physical.Wire`. -/

namespace Silmaril.Formats.Feather.V1.Canonical

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (paddedLength dataStart)

/-- The written buffers of one PrimitiveArray at `start`: each pair is the
buffer's position and its content length. -/
def arrayBuffers (input : KBytes) (array : PrimitiveArray) (start : Nat) : List (Nat × Nat) :=
  let bitmap := if array.nullCount = 0 then [] else [(start, (array.length + 7) / 8)]
  let body := start + Plain.bitmapLength array
  bitmap ++ match array.type with
  | .bool => [(body, (array.length + 7) / 8)]
  | .utf8 | .binary | .largeUtf8 | .largeBinary =>
    let width := Binary.offsetWidth array.type
    [(body, width * (array.length + 1)),
      (Plain.dataStartAt width array start,
        Plain.offsetWordAt width input array start array.length)]
  | type => [(body, Plain.intWidth type * array.length)]

/-- The written buffers of one column of kind `kind` at `start`. -/
def columnBuffers (input : KBytes) (start : Nat) (column : Column) :
    Category.Kind → List (Nat × Nat)
  | .category metadata => arrayBuffers input column.values start ++
      arrayBuffers input metadata.levels (Category.levelsStart column.values start)
  | _ => arrayBuffers input column.values start

/-- The written buffers of the columns from `cursor`, in file order. -/
def fileBuffers (input : KBytes) : Nat → List Column → List Category.Kind → List (Nat × Nat)
  | cursor, column :: columns, kind :: kinds =>
    columnBuffers input cursor column kind ++
      fileBuffers input (cursor + Category.extent column kind) columns kinds
  | _, _, _ => []

/-- The padding after a buffer's `length` content bytes at `position` is
zero, up to `paddedLength length`. -/
def ZeroPadded (input : KBytes) (buffer : Nat × Nat) : Prop :=
  ∀ index, buffer.2 ≤ index → index < paddedLength buffer.2 →
    input.read (buffer.1 + index) 1 = 0

/-- The canonical-writer refinement of the mixed physical relation. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (cells : List Physical.Cells) (observation : List Physical.PhysicalColumn) : Prop where
  physical : Physical.Wire framing table cells observation
  padding : ∀ buffer ∈ fileBuffers input dataStart table.columns (cells.map Physical.Cells.kind),
    ZeroPadded input buffer

/-! ## A checker -/

def zeroPadded (input : KBytes) (buffer : Nat × Nat) : Bool :=
  (List.range (paddedLength buffer.2 - buffer.2)).all fun k =>
    input.read (buffer.1 + buffer.2 + k) 1 == 0

/-- The padding check on the buffers of the metadata the reader returns. -/
def paddingChecked {input : KBytes} (framing : LegacyFraming input) : Bool :=
  match Category.readMetadata framing with
  | .ok (table, kinds) => (fileBuffers input dataStart table.columns kinds).all (zeroPadded input)
  | .error _ => false

inductive ProfileError where
  | physical (error : Physical.ProfileError)
  | padding (position : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkPadding (input : KBytes) : List (Nat × Nat) → Except ProfileError Unit
  | [] => .ok ()
  | buffer :: buffers =>
    if zeroPadded input buffer then checkPadding input buffers
    else .error (.padding (buffer.1 + buffer.2))

def readFile {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError (List Physical.PhysicalColumn) := do
  let (table, kinds) ← (Category.readMetadata framing).mapError (.physical ∘ .metadata)
  ensure (input.read 4 4 = 0) (.physical .headerPadding)
  let cells ← (Physical.checkColumns input framing.metadataStart table.numRows 0 dataStart
    table.columns kinds).mapError .physical
  checkPadding input (fileBuffers input dataStart table.columns kinds)
  return Physical.physical table.columns cells

end Silmaril.Formats.Feather.V1.Canonical
