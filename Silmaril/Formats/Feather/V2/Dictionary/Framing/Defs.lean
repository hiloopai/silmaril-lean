module

public import Silmaril.Formats.Feather.V2.Dictionary.Updates.Defs

/-! Independent structural evidence for a singleton dictionary file.
The two copies carry separate FlatBuffers addresses and may encode defaults
differently. Equality is on the field returned by the bounded native profile. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Framing

open Arrow (FileBlock)
open Arrow.FileReader (FooterSpan)
open Arrow.Dictionary (Field DeltaFileFooter)
open V1 (FBTable)
open V1.FlatBuffers
open Temporal.Metadata (TextAt VectorAt EmptyVector BlockAt MessageAt)

/-- [DictionaryEncoding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L489-L539).
An absent table implies signed Int32. A present table must explicitly
specify both width and signedness for this profile. -/
inductive IndexTypeAt (s : KBytes) (t : FBTable) : Prop where
  | omitted : RefField s t 1 none → IndexTypeAt s t
  | explicit (k : FBTable) : RefField s t 1 (some k.start) → TableAt s k →
      k.slots ≤ 2 → ScalarField s k 0 4 32 → ScalarField s k 1 1 1 → IndexTypeAt s t

/-- Utf8 is the decoded type. The signed ID identifies the dictionary.
The ordered bit is metadata and imposes no comparison on values here. -/
structure FieldAt (s : KBytes) (pos : Nat) (f : Field) where
  field : FBTable
  utf8 : FBTable
  encoding : FBTable
  name : Option String
  word : Nat
  link : UOffset s pos field.start
  layout : TableAt s field
  shape : field.slots ≤ 7
  label : TextAt s field 0 name
  normalized : name.getD "" = f.name
  nullable : ScalarField s field 1 1 (if f.nullable then 1 else 0)
  tag : ScalarField s field 2 1 5
  typeRef : RefField s field 3 (some utf8.start)
  typeTable : TableAt s utf8
  typeShape : utf8.slots = 0
  dictRef : RefField s field 4 (some encoding.start)
  dictTable : TableAt s encoding
  dictShape : encoding.slots ≤ 4
  id : ScalarField s encoding 0 8 word
  signedId : signedValue 8 word = f.id
  indexType : IndexTypeAt s encoding
  ordered : ScalarField s encoding 2 1 (if f.ordered then 1 else 0)
  dense : ScalarField s encoding 3 2 0
  children : EmptyVector s field 5 4
  custom : EmptyVector s field 6 4

structure SchemaAt (ipc : Arrow.Limits) (s : KBytes) (t : FBTable) (f : Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  fields : VectorAt s t 1 4 4 first 1
  cap : 1 ≤ ipc.fields
  custom : EmptyVector s t 2 4
  features : EmptyVector s t 3 8
  field : FieldAt s first f

structure Leading (ipc : Arrow.Limits) (input : KBytes) (size : Nat) (f : Field) where
  envelope : Arrow.EnvelopeWire ipc input.toList 8 (.metadata size)
  message : MessageAt ipc (input.slice 16 size) 1 0
  schema : SchemaAt ipc (input.slice 16 size) message.payload f

/-- The footer's first count guard precedes even the custom metadata check. -/
structure CountAt (ipc : Arrow.Limits) (s : KBytes) (t : FBTable) (first count : Nat) : Prop where
  source : s.wf = true
  budget : s.len ≤ ipc.metadataBytes
  root : UOffset s 0 t.start
  layout : TableAt s t
  shape : t.slots ≤ 5
  version : ScalarField s t 0 2 4
  vector : VectorAt s t 2 24 8 first count

/-- [Footer and Block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50).
Metadata extent includes the modern prefix in the native file reader.
Both lists follow original vector order, including zero-body descriptors. -/
structure FooterHead (ipc : Arrow.Limits) (s : KBytes) (f : Field) (deltas : Nat) where
  root : FBTable
  payload : FBTable
  first : Nat
  count : CountAt ipc s root first (deltas + 1)
  custom : EmptyVector s root 4 4
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : SchemaAt ipc s payload f

def BlocksAt (s : KBytes) (first : Nat) (bs : List FileBlock) : Prop :=
  List.Forall₂ (fun i b => BlockAt s (first + 24 * i) b) (List.range bs.length) bs

structure FooterAt (ipc : Arrow.Limits) (s : KBytes) (f : DeltaFileFooter) where
  head : FooterHead ipc s f.field f.deltas.length
  dictionaries : BlocksAt s head.first (f.base :: f.deltas)
  first : Nat
  vector : VectorAt s head.root 3 24 8 first f.records.length
  records : BlocksAt s first f.records

/-- Complete words with at least one sign bit set. -/
def NegativeBlock (s : KBytes) (pos : Nat) : Prop :=
  ∃ a m b, s.readLE pos 8 = some a ∧ s.readLE (pos + 8) 4 = some m ∧
    s.readLE (pos + 16) 8 = some b ∧ (2^63 ≤ a ∨ 2^31 ≤ m ∨ 2^63 ≤ b)

open Arrow.Dictionary.File.Delta (BlockRole OpenError)

def FitsHere (start cursor : Nat) (b : FileBlock) : Prop :=
  b.offset = cursor ∧ b.offset % 8 = 0 ∧ 8 ≤ b.metadataLength ∧
    b.metadataLength % 8 = 0 ∧ b.bodyLength % 8 = 0 ∧ b.endOffset ≤ start

/-- The first break in physical coverage retains the original vector ordinal. -/
inductive BreakAt (start : Nat) : Nat → List (BlockRole × FileBlock) → OpenError → Prop where
  | terminal {p} : p + 8 ≠ start → BreakAt start p [] (.file (.eos p (.malformed .trailingBytes)))
  | dictionary {p i b rest} : ¬ FitsHere start p b →
      BreakAt start p ((.dictionary i, b) :: rest) (.dictionary i b.offset (.descriptor (.malformed .batchLayout)))
  | record {p i b rest} : ¬ FitsHere start p b →
      BreakAt start p ((.record i, b) :: rest) (.file (.descriptor (.record i) b.offset (.malformed .batchLayout)))
  | more {p role b rest e} : FitsHere start p b → BreakAt start b.endOffset rest e →
      BreakAt start p ((role, b) :: rest) e

structure Trailer (lim : Arrow.Dictionary.File.Limits) (input : KBytes) (span : FooterSpan input) : Prop where
  wire : input.len ≤ lim.wireBytes
  tree : Arrow.Dictionary.Stream.Internal.boundedSource 32 input = true
  leading : input.read 0 6 = Arrow.FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = Arrow.FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signed : span.length < 2^31
  cap : span.length ≤ lim.ipc.metadataBytes
  room : 8 ≤ span.start

/-- Declared coverage and the bytes at the terminal cursor are separate
obligations. No dictionary or record frame is parsed by these stages. -/
structure FileAt (lim : Arrow.Dictionary.File.Delta.Limits) (input : KBytes) (f : DeltaFileFooter) where
  span : FooterSpan input
  trailer : Trailer lim.file input span
  footer : FooterAt lim.file.ipc (input.slice span.start span.length) f
  deltas : f.deltas.length ≤ lim.deltas
  records : f.records.length ≤ lim.file.ipc.batches
  size : Nat
  leading : Leading lim.file.ipc input size f.field
  room : 16 + size + 8 ≤ span.start
  fits : Arrow.FileReader.BlocksFit span.start (16 + size)
    ((Arrow.Dictionary.File.Delta.physicalLayout f).map Prod.snd)
  eos : Arrow.EnvelopeWire lim.file.ipc input.toList (span.start - 8) .eos

end Silmaril.Formats.Feather.V2.Dictionary.Framing
