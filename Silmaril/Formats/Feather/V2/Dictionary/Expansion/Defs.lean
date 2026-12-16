module

public import Silmaril.Formats.Feather.V2.Dictionary.Records.Defs

/-! Independent evidence for a single indexed dictionary batch. The
[index bitmap](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1025-L1072)
determines the column null count even when a live index selects a null entry.
The field has [signed Int32 indices](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L494-L511),
either explicit or by default, in the singleton uncompressed LE V5 profile. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Expansion

open Arrow (Buffer FieldNode)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.Stream (Batch DictionaryValues Error Indices referenceCell referenceExpand)
open Arrow.Dictionary.Stream.Internal (indexField)
open Arrow.Dictionary.File (BatchError)
open Updates (Entry)

def tagged (xs : Indices) : Arrow.Column := xs.map (Option.map Arrow.Value.int32)

/-- Every slot owns four bytes. Only a set validity bit exposes their signed value. -/
def Slot (bitmap data : KBytes) (i : Nat) (x : Option Int32) : Prop :=
  Payload.Bit bitmap i x.isSome ∧ 4 * i + 4 ≤ data.len ∧
    ∀ v, x = some v → v = Int32.ofNat (KBytes.leVal ((data.toList.drop (4 * i)).take 4))

/-- Bitmap and word extents may include unused bytes. Count only logical rows. -/
structure Cells (node : FieldNode) (bitmap data : KBytes) (xs : Indices) : Prop where
  validity : Arrow.Body.BitmapExtent bitmap node.length
  storage : 4 * node.length ≤ data.len
  slots : List.Forall₂ (Slot bitmap data) (List.range node.length) xs

/-- Exactly two descriptors in schema order, including for a zero-row batch. -/
structure Layout (f : Field) (m : BatchMessage) where
  node : FieldNode
  bitmap : Buffer
  data : Buffer
  nodes : m.metadata.nodes = [node]
  buffers : m.metadata.buffers = [bitmap, data]
  fits : m.metadata.Fits [indexField f] m.bodyLength

def window (input : KBytes) (start : Nat) (m : BatchMessage) (b : Buffer) : KBytes :=
  Arrow.Body.sliceBuffer (input.slice start m.bodyLength) b

/-- Targeted column outcomes after aligned framing and the row allowance.
A failed guard needs no evidence about later stages. -/
inductive ColumnAt (ipc : Arrow.Limits) (input : KBytes) (start : Nat) (f : Field)
    (m : BatchMessage) : Except Error Indices → Prop where
  | cap (large : ipc.bodyBytes < m.bodyLength) : ColumnAt ipc input start f m (.error (.body (.limit .bodyBytes)))
  | layout (cap : m.bodyLength ≤ ipc.bodyBytes) (bad : ¬ m.metadata.Fits [indexField f] m.bodyLength) :
      ColumnAt ipc input start f m (.error (.body (.malformed .batchLayout)))
  | bitmap (cap : m.bodyLength ≤ ipc.bodyBytes) (l : Layout f m)
      (short : ¬ Arrow.Body.BitmapExtent (window input start m l.bitmap) l.node.length) :
      ColumnAt ipc input start f m (.error (.column (.malformed .validityBitmap)))
  | words (cap : m.bodyLength ≤ ipc.bodyBytes) (l : Layout f m)
      (bits : Arrow.Body.BitmapExtent (window input start m l.bitmap) l.node.length)
      (short : l.data.length < 4 * l.node.length) :
      ColumnAt ipc input start f m (.error (.column (.malformed .bodyValues)))
  | count (cap : m.bodyLength ≤ ipc.bodyBytes) (l : Layout f m) {xs : Indices}
      (cells : Cells l.node (window input start m l.bitmap) (window input start m l.data) xs)
      (bad : xs.countP Option.isNone ≠ l.node.nullCount) :
      ColumnAt ipc input start f m (.error (.column (.malformed .validityBitmap)))
  | valid (cap : m.bodyLength ≤ ipc.bodyBytes) (l : Layout f m) {xs : Indices}
      (cells : Cells l.node (window input start m l.bitmap) (window input start m l.data) xs)
      (count : xs.countP Option.isNone = l.node.nullCount) : ColumnAt ipc input start f m (.ok xs)

/-- Lookup stops at the first bad live index. No lookup obligation on the suffix. -/
inductive FirstBad (dict : DictionaryValues) : Nat → Indices → Error → Prop where
  | negative {i x xs} (bad : x.toInt < 0) : FirstBad dict i (some x :: xs) (.negativeIndex i x)
  | past {i x xs} (sign : 0 ≤ x.toInt) (bad : dict.length ≤ x.toInt.toNat) :
      FirstBad dict i (some x :: xs) (.indexOutOfBounds i x.toInt.toNat dict.length)
  | next {i x xs e} (valid : (referenceCell dict x).isSome = true)
      (tail : FirstBad dict (i + 1) xs e) : FirstBad dict i (x :: xs) e

/-- Expansion follows validation of the complete selected column, even on lookup failure. -/
inductive BatchAt (ipc : Arrow.Limits) (input : KBytes) (start : Nat) (f : Field)
    (m : BatchMessage) (dict : DictionaryValues) : Except Error Batch → Prop where
  | column {e} (bad : ColumnAt ipc input start f m (.error e)) : BatchAt ipc input start f m dict (.error e)
  | index {xs e} (col : ColumnAt ipc input start f m (.ok xs)) (bad : FirstBad dict 0 xs e) :
      BatchAt ipc input start f m dict (.error e)
  | valid {xs ys} (col : ColumnAt ipc input start f m (.ok xs)) (lookup : referenceExpand dict xs = some ys) :
      BatchAt ipc input start f m dict (.ok ⟨xs, ys⟩)

/-- Absent ordinals need no record body. Present errors carry the original frame offset. -/
inductive SelectionAt (ipc : Arrow.Limits) (input : KBytes) (f : Field) (dict : DictionaryValues) :
    Option Entry → Except BatchError (Option Batch) → Prop where
  | absent : SelectionAt ipc input f dict none (.ok none)
  | present {d m r} (body : BatchAt ipc input (d.offset + d.metadataLength) f m dict r) :
      SelectionAt ipc input f dict (some (d, m)) ((r.map some).mapError (BatchError.mk d.offset))

end Silmaril.Formats.Feather.V2.Dictionary.Expansion
