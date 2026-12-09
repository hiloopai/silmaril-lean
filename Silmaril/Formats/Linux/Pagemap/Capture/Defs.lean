module

public import Silmaril.Formats.Linux.Pagemap.Entry
public import Silmaril.Formats.Linux.Pagemap.KPage
public import Silmaril.Formats.Linux.Pagemap.WordBytes

/-! Typed parsers for the four proc files and an index for disjoint capture windows. -/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

/-- Absolute record key in one process's pagemap. -/
structure VirtualPage where
  number : Nat
  deriving DecidableEq, Repr

/-- Absolute record key in the system-wide kpage files. -/
structure PFN where
  number : Nat
  deriving DecidableEq, Repr

inductive ProcFile where
  | pagemap
  | kpageflags
  | kpagecount
  | kpagecgroup
  deriving DecidableEq, Repr

/-- Bytes and a request in file coordinates. The request can be a subwindow of the bytes. -/
structure WordCapture where
  bytes : KBytes
  window : WordWindow

/-- Require all the supplied bytes, starting at the given file byte offset. -/
def WordCapture.whole (bytes : KBytes) (fileOffset : Nat) : WordCapture :=
  ⟨bytes, WordWindow.whole bytes fileOffset⟩

namespace ProcFile

def Record : ProcFile → Type
  | .pagemap => Raw
  | .kpageflags => KPageFlags
  | .kpagecount => KPageCount
  | .kpagecgroup => KPageCgroup

def Key : ProcFile → Type
  | .pagemap => VirtualPage
  | _ => PFN

def keyNumber : (file : ProcFile) → file.Key → Nat
  | .pagemap, key => key.number
  | .kpageflags, key => key.number
  | .kpagecount, key => key.number
  | .kpagecgroup, key => key.number

def decode : (file : ProcFile) → UInt64 → file.Record
  | .pagemap => Pagemap.decode
  | .kpageflags => KPageFlags.decode
  | .kpagecount => KPageCount.decode
  | .kpagecgroup => KPageCgroup.decode

def parseArray (file : ProcFile) (order : ByteOrder) (capture : WordCapture) :
    Except WordError (ArrayTable file.Record) :=
  WordBytes.parseArray order file.decode capture.bytes capture.window

def parseList (file : ProcFile) (order : ByteOrder) (capture : WordCapture) :
    Except WordError (ListTable file.Record) :=
  WordBytes.parseList order file.decode capture.bytes capture.window

def parseTree (file : ProcFile) (order : ByteOrder) (capture : WordCapture) :
    Except WordError (TreeTable file.Record) :=
  WordBytes.parseTree order file.decode capture.bytes capture.window

/-- Validate the window and read at most one record directly from the bytes. -/
def lookup (file : ProcFile) (order : ByteOrder) (capture : WordCapture) (key : file.Key) :
    Except WordError (Option file.Record) :=
  WordBytes.lookup order file.decode capture.bytes capture.window (file.keyNumber key)

/-- Parse once for repeated queries through a typed Option-valued map. -/
def parseMap (file : ProcFile) (order : ByteOrder) (capture : WordCapture) :
    Except WordError (file.Key → Option file.Record) :=
  (file.parseArray order capture).map fun table key => table.lookup (file.keyNumber key)

end ProcFile

inductive WindowError where
  | word (window : WordWindow) (reason : WordError)
  | unorderedOrOverlapping
  deriving DecidableEq, Repr

namespace WindowIndex

variable {α : Type}

/-- Exclusive end key of a dense table. -/
def stop (table : ArrayTable α) : Nat := table.first + table.records.size

/-- Each window begins at or after the preceding end. Empty windows obey the same
ordering rule. The runtime check compares adjacent windows. -/
def OrderedFrom (lower : Nat) : List (ArrayTable α) → Prop
  | [] => True
  | table :: rest => lower ≤ table.first ∧ OrderedFrom (stop table) rest

instance (lower : Nat) (windows : List (ArrayTable α)) :
    Decidable (OrderedFrom lower windows) :=
  match windows with
  | [] => isTrue trivial
  | table :: rest =>
    letI := instDecidableOrderedFrom (stop table) rest
    inferInstanceAs (Decidable (lower ≤ table.first ∧ OrderedFrom (stop table) rest))

end WindowIndex

/-- Dense arrays in file order, searchable by absolute record key. The ordering
certificate is erased in compiled code. -/
structure WindowIndex (α : Type) where
  windows : Array (ArrayTable α)
  ordered : WindowIndex.OrderedFrom 0 windows.toList

namespace WindowIndex

variable {α : Type}

def ofArrays (windows : List (ArrayTable α)) : Except WindowError (WindowIndex α) :=
  if h : OrderedFrom 0 windows then .ok ⟨windows.toArray, by simpa using h⟩
  else .error .unorderedOrOverlapping

/-- Search the half-open interval of window indices `[lo, hi)`. Fuel provides
structural recursion. Each recursive call discards at least half the interval. -/
def search (windows : Array (ArrayTable α)) (key : Nat) :
    (fuel lo hi : Nat) → Option α
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      match windows[mid]? with
      | none => none
      | some table =>
        if key < table.first then search windows key fuel lo mid
        else if stop table ≤ key then search windows key fuel (mid + 1) hi
        else table.lookup key
    else none

/-- Binary search by window followed by one dense array lookup. -/
def lookup (index : WindowIndex α) (key : Nat) : Option α :=
  search index.windows key index.windows.size 0 index.windows.size

end WindowIndex

/-- Parse each selected window in input order, then validate the per-file ordering. -/
def ProcFile.parseWindows (file : ProcFile) (order : ByteOrder) (captures : List WordCapture) :
    Except WindowError (WindowIndex file.Record) := do
  let tables ← captures.mapM fun capture =>
    (file.parseArray order capture).mapError (.word capture.window)
  WindowIndex.ofArrays tables

end Silmaril.Formats.Linux.Pagemap
