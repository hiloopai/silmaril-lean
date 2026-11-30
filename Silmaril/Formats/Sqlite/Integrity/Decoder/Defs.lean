module
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs

/-! # A reference decoder (untrusted)

`decode?` reads the decoded database a file denotes, for use with
`checkFile`. It is not trusted and nothing is proved about it: `checkFile`
checks its output against `Realizes`, and `Layout/Thms.lean` shows the
realizing database is unique. A file the decoder cannot read (a header field
past the end, a cell pointer outside its page, or a page count implausibly
larger than the file) gives no verdict. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

def decodeHeader? (file : Bytes) : Option Header := do
  let view := fileView file
  pure {
    pageSizeField := ← view.be? 16 2, writeVersion := ← view.be? 18 1,
    readVersion := ← view.be? 19 1, reserved := ← view.be? 20 1,
    changeCounter := ← view.be? 24 4, pageCount := ← view.be? 28 4,
    freelistTrunk := ← view.be? 32 4, freelistCount := ← view.be? 36 4,
    schemaFormat := ← view.be? 44 4, largestRoot := ← view.be? 52 4,
    encoding := ← view.be? 56 4, incrementalVacuum := ← view.be? 64 4,
    versionValidFor := ← view.be? 92 4 }

def decodeLeaf? (page : File.View) (usableSize number : Nat) (kind : LeafKind) : Option Leaf := do
  let at_ := headerOffset number
  let firstFreeblock ← page.be? (at_ + 1) 2
  let count ← page.be? (at_ + 3) 2
  let contentStartField ← page.be? (at_ + 5) 2
  let fragmented ← page.be? (at_ + 7) 1
  let offsets ← (List.range count).mapM fun i => page.be? (at_ + 8 + 2 * i) 2
  let cells := offsets.map (cellAt (usablePrefix page usableSize) kind usableSize)
  pure {
    kind, firstFreeblock, contentStartField, fragmented, cells
    reservedTail := (List.range' usableSize (page.length - usableSize)).filterMap page.get?
    unallocated := (uncovered cells (at_ + 8 + 2 * cells.length) usableSize).filterMap page.get? }

def decodePage? (file : Bytes) (header : Header) (number : Nat) : Option Page :=
  match pageView? file header number with
  | none => some .absent
  | some page =>
    match page.get? (headerOffset number) with
    | none => some .absent
    | some byte =>
      if byte.toNat = 13 then .leaf <$> decodeLeaf? page header.usableSize number .table
      else if byte.toNat = 10 then .leaf <$> decodeLeaf? page header.usableSize number .index
      else if byte.toNat = 5 then some (.interior .table)
      else if byte.toNat = 2 then some (.interior .index)
      else some (.other byte.toNat)

def decode? (file : Bytes) : Option Database := do
  let header ← decodeHeader? file
  guard (header.pageCount ≤ file.length / 512 + 1)
  let pages ← (List.range header.pageCount).mapM fun i => decodePage? file header (i + 1)
  pure ⟨header, file.length, pages⟩

end Silmaril.Formats.Sqlite.Integrity
