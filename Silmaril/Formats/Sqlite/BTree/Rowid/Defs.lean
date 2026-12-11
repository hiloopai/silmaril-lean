module

public import Silmaril.Formats.Sqlite.File.Freeblocks.Defs
public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Std.Data.TreeSet.Basic

/-!
# Forward cursor over an immutable SQLite rowid table

Pass a clean main image from `File.parse?`. The caller excludes concurrent
changes and hot rollback journals. Both file format versions must be 1.
Page 1 holds sqlite_schema. Other roots come from the catalog.

Validation is lazy. `openCursor` checks enough structure to reach the first
leaf, and `Cursor.next` checks the next needed leaf/interior pages and any
overflow chain for the row it returns. A returned prefix is no guarantee about
later rows, other roots or freelist ownership; only `Cursor.next = ok none`
means this cursor has finished checking its one rowid table tree. This is not
global integrity checking, does not read index trees, and does not account for
hot rollback journals or WAL content. See
[SQLite file format §§1.6–1.7, 2.1](https://sqlite.org/fileformat2.html).
-/

public section
namespace Silmaril.Formats.Sqlite.BTree.Rowid

/-- Per scan, count distinct pages (including pending children and overflow).
Depth counts the root. Payload and record header limits are bytes per row. -/
structure Limits where
  maxPages : Nat := 1048576
  maxDepth : Nat := 20
  maxPayloadBytes : Nat := 67108864
  maxHeaderBytes : Nat := 8192
  deriving Repr

inductive Error where
  | formatVersion
  | pageReference (page : Nat)
  | pageKind (page : Nat)
  | layout (page : Nat)
  | keyOrder (page : Nat)
  | depth (page : Nat)
  | overflow (rowid : Int64)
  | record (rowid : Int64)
  | pageLimit
  | payloadLimit
  | headerLimit
  deriving Repr, DecidableEq

/-- Each pending subtree owns an exclusive lower and inclusive upper bound. -/
private structure Subtree where
  number : Nat
  depth : Nat
  lo : Int
  hi : Int

private structure Cell where
  page : Nat
  key : Int64
  head : File.View
  size : Nat
  first : Nat

/-- The page set detects shared pages and cycles. Only the current leaf's
cell descriptors and unvisited siblings on the descent path are retained. -/
structure Cursor where
  private mk ::
  private image : File.Image
  private limits : Limits
  private pages : Std.TreeSet Nat
  private pending : List Subtree
  private leafDepth : Option Nat
  private cells : List Cell

/-- Pages claimed so far by this cursor, including visited b-tree pages and any
visited overflow pages. On the cursor returned by `Cursor.nextWithCursor` with
`none`, this is the complete page set for the scanned rowid-table tree and its
admitted overflow chains. -/
def Cursor.claimedPages (cursor : Cursor) : List Nat :=
  cursor.pages.toList

private def claim (image : File.Image) (limits : Limits) (pages : Std.TreeSet Nat)
    (number : Nat) : Except Error (Std.TreeSet Nat) := do
  if number == 0 || number > image.pageCount || number == image.header.lockPage ||
      image.header.isPointerMapPage number || (number == 1 && !pages.isEmpty) then
    throw (.pageReference number)
  if pages.size >= limits.maxPages then throw .pageLimit
  let (seen, pages) := pages.containsThenInsert number
  if seen then throw (.pageReference number)
  return pages

/-- Check the freeblocks and fragment count in a usable b-tree page.
The caller supplies the decoded content-area start, first freeblock, fragment
count and complete cell spans. It must check the header and pointer-array
bounds and establish that each span is a nonempty cell on this page. -/
def checkSpace (page : File.View) (content free fragments : Nat)
    (cells : Array File.Freeblocks.Span) : Bool := Id.run do
  if fragments > 60 then return false
  let some blocks := File.Freeblocks.read? page content (page.length / 4) free
    | return false
  -- btreeComputeFreeSpace checks the first block against content.
  -- Only subsequent blocks need four bytes after the preceding block.
  let mut minStart := content
  for block in blocks do
    if block.start < minStart then return false
    minStart := block.stop + 4
  let mut stop := content
  let mut gaps := 0
  for span in (cells ++ blocks.toArray).qsort (·.start < ·.start) do
    if span.start < stop || span.stop > page.length then return false
    gaps := gaps + (span.start - stop)
    stop := span.stop
  return gaps + (page.length - stop) == fragments

/-- Validate one page in pointer order, checking physical extents separately.
A zero-cell interior is legal only as the page-one wrapper around a child. -/
private def visit (c : Cursor) (tree : Subtree) : Except Error Cursor := do
  let n := tree.number
  let bad := Error.layout n
  let some page := c.image.usablePage? n | throw (.pageReference n)
  let h := Integrity.headerOffset n
  let some kind := page.get? h | throw bad
  if kind != 5 && kind != 13 then throw (.pageKind n)
  let leaf := kind == 13
  let some free := page.be? (h + 1) 2 | throw bad
  let some count := page.be? (h + 3) 2 | throw bad
  let some field := page.be? (h + 5) 2 | throw bad
  let some fragments := page.be? (h + 7) 1 | throw bad
  let content := Integrity.contentStartOfField field
  let pointers := h + if leaf then 8 else 12
  if pointers + 2 * count > content || content > page.length then throw bad
  if count == 0 && !(if leaf then tree.depth == 1 else n == 1) then throw bad
  let mut spans := #[]
  let mut pages := c.pages
  let mut children := []
  let mut cells := []
  let mut lo := tree.lo
  for i in [:count] do
    let some start := page.be? (pointers + 2*i) 2 | throw bad
    if start < content then throw bad
    if leaf then
      let some (size, some key, pos) := Integrity.cellHeader? page .table start | throw bad
      if key.toInt <= lo || key.toInt > tree.hi then throw (.keyOrder n)
      lo := key.toInt
      if size < 2 || size >= 2^31 then throw bad
      let kept := Integrity.Overflow.localSize .tableLeaf page.length size
      let some head := page.sub? pos kept | throw bad
      let endPos := pos + kept
      let first ← if kept == size then pure 0 else do
        let some link := page.be? endPos 4 | throw bad
        if link == 0 then throw bad
        pure link
      cells := ⟨n, key, head, size, first⟩ :: cells
      spans := spans.push ⟨start, endPos + if first == 0 then 0 else 4⟩
    else
      let some cell := Integrity.Interior.readCell? page page.length .table start | throw bad
      let .rowid key := cell.key | throw bad
      if key.toInt <= lo || key.toInt >= tree.hi then throw (.keyOrder n)
      pages ← claim c.image c.limits pages cell.leftChild
      children := ⟨cell.leftChild, tree.depth + 1, lo, key.toInt⟩ :: children
      lo := key.toInt
      spans := spans.push ⟨start, cell.keyEnd⟩
  unless checkSpace page content free fragments spans do throw bad
  if leaf then
    if c.leafDepth.any (· != tree.depth) then throw (.depth n)
    return { c with cells := cells.reverse, leafDepth := some tree.depth }
  let some right := page.be? (h + 8) 4 | throw bad
  pages ← claim c.image c.limits pages right
  let last : Subtree := ⟨right, tree.depth + 1, lo, tree.hi⟩
  return { c with pages, pending := children.reverseAux (last :: c.pending) }

private def descend (cursor : Cursor) : Except Error Cursor := do
  let mut c := cursor
  for _ in [:20] do
    let tree :: rest := c.pending | return c
    if tree.depth > min 20 c.limits.maxDepth then throw (.depth tree.number)
    c ← visit { c with pending := rest } tree
    if !c.cells.isEmpty || c.pending.isEmpty then return c
  let tree :: _ := c.pending | return c
  throw (.depth tree.number)

/-- Open and descend to the first leaf. An empty root yields an empty cursor. -/
def openCursor (image : File.Image) (root : Nat) (limits : Limits := {}) : Except Error Cursor := do
  if image.header.readVersion != 1 || image.header.writeVersion != 1 then throw .formatVersion
  let pages ← claim image limits ∅ root
  descend ⟨image, limits, pages, [⟨root, 1, -2^63 - 1, 2^63 - 1⟩], none, []⟩

/-- Copy only spilled records. Each nonterminal page supplies exactly U-4
bytes, and the final page must end the chain even when it is full. -/
private def payload (c : Cursor) (cell : Cell) : Except Error (File.View × Cursor × List Nat) := do
  if cell.size > c.limits.maxPayloadBytes then throw .payloadLimit
  if cell.first == 0 then return (cell.head, c, [])
  let usable := c.image.header.usableSize
  let count := Integrity.Overflow.overflowPages usable cell.size cell.head.length
  if count > c.image.pageCount - c.pages.size then throw (.overflow cell.key)
  if count > c.limits.maxPages - c.pages.size then throw .pageLimit
  let mut pages := c.pages
  let mut chainPages := []
  let mut link := cell.first
  let mut bytes := cell.head.materialize.data
  for _ in [:count] do
    pages ← claim c.image c.limits pages link
    chainPages := link :: chainPages
    let some page := c.image.usablePage? link | throw (.pageReference link)
    let some next := page.be? 0 4 | throw (.overflow cell.key)
    let take := min (usable - 4) (cell.size - bytes.size)
    bytes := page.source.data.copySlice (page.start + 4) bytes bytes.size take false
    link := next
  if link != 0 || bytes.size != cell.size then throw (.overflow cell.key)
  return (File.View.ofBytes ⟨bytes⟩, { c with pages }, chainPages.reverse)

/-- A rowid-table row as read by the cursor: the signed rowid, the exact record
payload bytes copied from the cell/overflow traversal, and the parsed record
view over those same bytes. This is the operation-facing projection for
rebuilders such as VACUUM: callers must not reconstruct `payload` by
re-encoding decoded values. -/
structure RawRecord where
  rowid : Int64
  cellPage : Nat
  overflowPages : List Nat
  payload : Bytes
  record : Record.Parsed

/-- Return the next row with its exact record payload bytes, retaining the
cursor even at end-of-scan so callers can inspect the complete claimed page set.
No alias substitution, text decoding, or schema defaults. Only a successful end
of scan returns `none`. -/
def Cursor.nextRawWithCursor (cursor : Cursor) : Except Error (Option RawRecord × Cursor) := do
  let c ← if cursor.cells.isEmpty then descend cursor else pure cursor
  let cell :: rest := c.cells | return (none, c)
  let (view, c, overflowPages) ← payload { c with cells := rest } cell
  let some (size, first) := Varint.readNat? view 0 | throw (.record cell.key)
  if size <= first || size > view.length then throw (.record cell.key)
  if size > c.limits.maxHeaderBytes then throw .headerLimit
  let some record := Record.parse? view | throw (.record cell.key)
  return (some ⟨cell.key, cell.page, overflowPages, view.materialize, record⟩, c)

/-- Return the next signed rowid and raw on-disk slots, retaining the cursor even
at end-of-scan so callers can inspect the complete claimed page set. No alias
substitution, text decoding, or schema defaults. Only a successful end of scan
returns `none`. Prefer `Cursor.nextRawWithCursor` for rebuilders that need the
original record payload bytes. -/
def Cursor.nextWithCursor (cursor : Cursor) : Except Error (Option (Int64 × Record.Parsed) × Cursor) := do
  let (row?, cursor) ← cursor.nextRawWithCursor
  match row? with
  | none => return (none, cursor)
  | some row => return (some (row.rowid, row.record), cursor)

/-- Return the next signed rowid and raw on-disk slots. No alias substitution,
text decoding, or schema defaults. Only a successful end of scan returns none.
Prefer `Cursor.nextRawWithCursor` for rebuilders that need the original record
payload bytes. -/
def Cursor.next (cursor : Cursor) : Except Error (Option (Int64 × Record.Parsed × Cursor)) := do
  let (row?, cursor) ← cursor.nextWithCursor
  match row? with
  | none => return none
  | some (rowid, record) => return some (rowid, record, cursor)

end Silmaril.Formats.Sqlite.BTree.Rowid
