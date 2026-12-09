module

public import Silmaril.Formats.Linux.Pagemap.Capture.Defs
public import Silmaril.Prelude.SparseTree.Defs

/-! Proc file contents over one requested interval, with one UInt64 per occupied leaf. -/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

open Silmaril.Prelude

/-- The layout stores window-relative words. The first absolute record key is a virtual
page number for pagemap and a physical frame number for each kpage file. -/
structure WordLayout where
  first : Nat
  words : Layout UInt64

namespace WordLayout

universe u
variable {α : Type u}

/-- Assemble eight individually addressed bytes in wire order. An unavailable byte
makes the entire word unavailable. -/
def groupWord (order : ByteOrder) (readByte : Nat → Option UInt8) (offset : Nat) : Option UInt64 :=
  ((List.range' offset 8).mapM readByte).map (WordBytes.wordSpec order)

/-- Group buffer-relative reads into a tree for the validated file window. The caller
supplies the exact logical byte length and a reader that returns `none` for uncaptured
bytes. Reads may cross any page boundary because every byte is addressed separately. -/
def group (order : ByteOrder) (length : Nat) (readByte : Nat → Option UInt8)
    (window : WordWindow) : Except WordError WordLayout :=
  (window.checkExtent length).map fun _ =>
    let height := minHeight window.count
    let word ordinal := if ordinal < window.count then
      groupWord order readByte (window.byteOffset ordinal)
      else none
    ⟨window.first, ⟨height, window.count, SparseTree.ofFn word height 0, minHeight_bound _⟩⟩

/-- Group a sparse byte layout using its exact byte extent. -/
def ofByteLayout (order : ByteOrder) (bytes : Layout UInt8) (window : WordWindow) :
    Except WordError WordLayout :=
  group order bytes.extent (fun i => bytes.tree.getLeaf i) window

/-- Group a byte rope via single-byte indexing. The existing parser reads packed
eight-byte spans from the same rope. -/
def ofCapture (order : ByteOrder) (capture : WordCapture) : Except WordError WordLayout :=
  group order capture.bytes.len capture.bytes.get? capture.window

/-- Decode every slot in key order, retaining vacant slots as `none`. -/
def records (layout : WordLayout) (decode : UInt64 → α) : ListTable (Option α) :=
  ⟨layout.first, layout.words.toOptionList.map (Option.map decode)⟩

/-- Decode one slot at an absolute key. Outside the window returns `pastEnd`, including
keys below the first key. A hole inside the window returns `vacant`. -/
def lookup (layout : WordLayout) (decode : UInt64 → α) (key : Nat) : Cell α :=
  if key < layout.first then .pastEnd
  else match layout.words.lookup (key - layout.first) with
    | .pastEnd => .pastEnd
    | .vacant => .vacant
    | .occupied word => .occupied (decode word)

/-- The option-valued projection used by the existing dense proc parser. -/
def lookup? (layout : WordLayout) (decode : UInt64 → α) (key : Nat) : Option α :=
  match layout.lookup decode key with
  | .occupied record => some record
  | _ => none

end WordLayout

namespace ProcFile

/-- Decode a word tree using the selected proc file's existing record decoder. -/
def wordRecords (file : ProcFile) (layout : WordLayout) : ListTable (Option file.Record) :=
  layout.records file.decode

/-- Look up a virtual page in pagemap or a PFN in a kpage file. -/
def lookupWords (file : ProcFile) (layout : WordLayout) (key : file.Key) : Cell file.Record :=
  layout.lookup file.decode (file.keyNumber key)

/-- Option-valued view of a typed word lookup. -/
def lookupWords? (file : ProcFile) (layout : WordLayout) (key : file.Key) : Option file.Record :=
  layout.lookup? file.decode (file.keyNumber key)

end ProcFile

end Silmaril.Formats.Linux.Pagemap
