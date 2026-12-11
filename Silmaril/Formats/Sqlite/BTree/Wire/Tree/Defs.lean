module

public import Silmaril.Formats.Sqlite.BTree.Wire.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-!
# Whole-tree assembly for SQLite b-tree wire pages

This module is an executable, bounded assembly layer over the page-local wire
views in `BTree.Wire`.  It follows child pointers for any of SQLite's four
ordinary b-tree page kinds (table/index × interior/leaf), reconstructs payloads
through the shared overflow reader, and returns physical evidence that can be
adapted directly to the shared ownership claims.

The result is intentionally structural.  Successful assembly means that pages
were reachable from the supplied root, had coherent page-local wire views, used
one table/index tree family, did not repeat any b-tree or overflow page within
this tree, stayed within bounds and resource limits, and that every spilled
payload chain was readable.  It is **not** a full integrity verdict: key order,
catalog-derived comparison/collation, schema/record interpretation, freelist
coverage, pointer-map validation and WAL/recovery context are separate
consumers.  Index interior cell payloads are preserved as entry data; rowid-table
interior keys are exposed only as separators, never as records.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite

/-- Resource limits for one tree assembly.  Depth counts the root page.
The page budget includes overflow pages. The byte budget applies per payload. -/
structure Limits where
  maxPages : Nat := 1048576
  maxDepth : Nat := 20
  maxPayloadBytes : Nat := 67108864
  maxOverflowPages : Nat := 1048576

/-- Structural failures: malformed page-local framing, bad references, or a
mixed table/index tree family. -/
inductive StructuralError where
  | pageReference (page : Nat)
  | reservedPage (page : Nat)
  | duplicatePage (page : Nat)
  | pageLayout (page : Nat)
  | mixedTreeKind (page : Nat) (expected found : Integrity.LeafKind)
  | childShape (page : Nat)
  | overflowChain (cellPage : Nat)
  deriving DecidableEq, Repr

/-- Limit failures are policy outcomes, not corruption verdicts. -/
inductive LimitError where
  | pageLimit
  | depth (page : Nat)
  | payloadBytes (cellPage : Nat) (length : Nat)
  | overflowPages (cellPage : Nat)
  deriving DecidableEq, Repr

/-- Assembly outcome.  There is deliberately no key-order/collation case here;
order consumers supply their own comparator to the projection. -/
inductive Error where
  | structural (error : StructuralError)
  | limit (error : LimitError)
  deriving DecidableEq, Repr

instance : Nonempty Error := ⟨.limit .pageLimit⟩

instance {α : Type} : Nonempty (Except Error α) := ⟨.error (.limit .pageLimit)⟩

/-- A validated overflow chain attached to one cell. -/
structure OverflowEvidence where
  cellPage : Nat
  first : Nat
  pages : List Nat
  bytes : List UInt8

/-- Page-local payload evidence, with the full payload bytes reconstructed when
needed through the shared overflow layer. -/
structure PayloadEvidence where
  kind : Integrity.Overflow.PayloadKind
  length : Nat
  localLength : Nat
  localSpan : Span
  overflowPointerSpan? : Option Span
  firstOverflow? : Option Nat
  chain? : Option OverflowEvidence
  bytes : List UInt8

/-- A cell's physical role within its page.  Spans are retained here; callers
that need schema/record interpretation should use the entry projection below. -/
structure CellEvidence where
  index : Nat
  kind : PageKind
  span : Span
  headerSpan : Span
  leftChild? : Option Nat
  rowid? : Option Int64
  payload? : Option PayloadEvidence

/-- A b-tree page together with its child-page relationships and cell roles. -/
structure PageEvidence where
  number : Nat
  kind : PageKind
  header : Header
  cells : List CellEvidence
  children : List Nat
  logical : LogicalPage

/-- The assembled physical tree. -/
inductive PhysicalTree where
  | leaf (page : PageEvidence)
  | node (page : PageEvidence) (children : List PhysicalTree)

namespace PhysicalTree

/-- The root page number. -/
def number : PhysicalTree → Nat
  | .leaf page => page.number
  | .node page _ => page.number

/-- Preorder page evidence. -/
def pagesEvidence : PhysicalTree → List PageEvidence
  | .leaf page => [page]
  | .node page children => page :: (children.map pagesEvidence).flatten

/-- Preorder b-tree page numbers. -/
def pages (tree : PhysicalTree) : List Nat := (tree.pagesEvidence.map (·.number))

/-- All non-root page numbers, in preorder. -/
def nonRootPages : PhysicalTree → List Nat
  | .leaf _ => []
  | .node _ children => (children.map pages).flatten

/-- Overflow chains referenced by cells, in preorder. -/
def overflowClaims : PhysicalTree → List Integrity.Ownership.ChainClaim
  | .leaf page => page.cells.filterMap fun cell => do
      let payload ← cell.payload?
      let chain ← payload.chain?
      pure { cell := chain.cellPage, pages := chain.pages }
  | .node page children =>
      let here := page.cells.filterMap fun cell => do
        let payload ← cell.payload?
        let chain ← payload.chain?
        pure { cell := chain.cellPage, pages := chain.pages }
      here ++ (children.map overflowClaims).flatten

/-- Shared ownership claim for this b-tree's reachable b-tree pages. -/
def treeClaim (tree : PhysicalTree) : Integrity.Ownership.TreeClaim :=
  { root := tree.number, pages := tree.nonRootPages }

/-- Alignment between the physical page preorder and the shared ownership tree
claim shape. -/
theorem treeClaim_pages (tree : PhysicalTree) :
    tree.treeClaim.root :: tree.treeClaim.pages = tree.pages := by
  cases tree <;> simp [treeClaim, number, nonRootPages, pages, pagesEvidence, List.map_flatten,
    Function.comp_def]
  rfl

end PhysicalTree

/-- Span-erased entry projection.  Table interior split keys are separators;
index interior cells keep their payload as record bytes without interpreting it. -/
inductive Entry where
  | tableRow (rowid : Int64) (payload : List UInt8)
  | tableSeparator (rowid : Int64)
  | indexRecord (payload : List UInt8)
  deriving DecidableEq, Repr

namespace Entry

/-- A helper for consumers that have a comparison/collation model. -/
def adjacentOrderedBy (compare : Entry → Entry → Ordering) (a b : Entry) : Bool :=
  match compare a b with
  | .lt => true
  | _ => false

end Entry

def cellEntry? (cell : CellEvidence) : Option Entry :=
  match cell.kind, cell.rowid?, cell.payload? with
  | .tableLeaf, some rowid, some payload => some (.tableRow rowid payload.bytes)
  | .tableInterior, some rowid, none => some (.tableSeparator rowid)
  | .indexLeaf, none, some payload => some (.indexRecord payload.bytes)
  | .indexInterior, none, some payload => some (.indexRecord payload.bytes)
  | _, _, _ => none

mutual
/-- In-order, span-erased entries for the tree.  This is logical entry data,
not an integrity/order verdict. -/
def PhysicalTree.entries : PhysicalTree → List Entry
  | .leaf page => page.cells.filterMap cellEntry?
  | .node page children => interleaveEntries children page.cells

def interleaveEntries : List PhysicalTree → List CellEvidence → List Entry
  | child :: children, cell :: cells => child.entries ++ (cellEntry? cell).toList ++ interleaveEntries children cells
  | children, _ => (children.map PhysicalTree.entries).flatten
end

namespace PhysicalTree

/-- Check adjacent projected entries with a caller-supplied comparator.  This
is the explicit seam for catalog-derived collations and WITHOUT ROWID primary
key comparison; unknown collations should withhold a comparator rather than
rejecting assembly. -/
def entriesOrderedBy (tree : PhysicalTree) (compare : Entry → Entry → Ordering) : Bool :=
  Integrity.adjacentOk (Entry.adjacentOrderedBy compare) tree.entries

end PhysicalTree

/-- Complete result for one root. -/
structure Assembly where
  root : Nat
  family : Integrity.LeafKind
  tree : PhysicalTree
  treeClaim : Integrity.Ownership.TreeClaim
  overflowClaims : List Integrity.Ownership.ChainClaim

namespace Assembly

/-- All ownership claims produced by this one tree, with a supplied freelist for
callers that want to compose several trees plus freelist evidence themselves. -/
def claimsWithFreelist (assembly : Assembly) (freelist : Integrity.Ownership.FreelistClaim) :
    Integrity.Ownership.Claims :=
  { trees := [assembly.treeClaim], chains := assembly.overflowClaims, freelist }

/-- Span-erased in-order entry projection. -/
def entries (assembly : Assembly) : List Entry := assembly.tree.entries

/-- Check the projection with an explicit comparator supplied by the caller. -/
def entriesOrderedBy (assembly : Assembly) (compare : Entry → Entry → Ordering) : Bool :=
  assembly.tree.entriesOrderedBy compare

end Assembly

structure State where
  pages : List Nat
  overflowPages : Nat

def throwStructural {α : Type} (e : StructuralError) : Except Error α :=
  throw (.structural e)

def throwLimit {α : Type} (e : LimitError) : Except Error α :=
  throw (.limit e)

def requireClaimable (image : File.Image) (page : Nat) : Except Error Unit := do
  if page == 0 || page > image.pageCount then throwStructural (.pageReference page)
  if page == image.header.lockPage || image.header.isPointerMapPage page then
    throwStructural (.reservedPage page)

def claimPage (image : File.Image) (limits : Limits) (state : State) (page : Nat) :
    Except Error State := do
  requireClaimable image page
  if state.pages.contains page then throwStructural (.duplicatePage page)
  if state.pages.length ≥ limits.maxPages then throwLimit .pageLimit
  pure { state with pages := page :: state.pages }

def claimOverflowPages (image : File.Image) (limits : Limits) (cellPage : Nat)
    (state : State) (pages : List Nat) : Except Error State := do
  if state.overflowPages + pages.length > limits.maxOverflowPages then
    throwLimit (.overflowPages cellPage)
  let mut state := state
  for page in pages do
    state ← claimPage image limits state page
  pure { state with overflowPages := state.overflowPages + pages.length }

def overflowGeometry (image : File.Image) : Integrity.Overflow.Geometry :=
  ⟨image.header.pageSize, image.header.usableSize, image.pageCount⟩

def readPayloadEvidence (image : File.Image) (limits : Limits) (pageNumber : Nat)
    (page : File.View) (payload : PayloadView) (state : State) : Except Error (PayloadEvidence × State) := do
  if payload.length > limits.maxPayloadBytes then throwLimit (.payloadBytes pageNumber payload.length)
  let g := overflowGeometry image
  -- Check both remaining budgets before following links or allocating the spilled bytes.
  let needed := Integrity.Overflow.overflowPages g.usable payload.length payload.localLength
  if state.overflowPages + needed > limits.maxOverflowPages then
    throwLimit (.overflowPages pageNumber)
  if needed > 0 && state.pages.length + needed > limits.maxPages then throwLimit .pageLimit
  let full ← match payload.readOverflow? (File.View.ofBytes image.source) g page with
    | some full => pure full
    | none => throwStructural (.overflowChain pageNumber)
  let chain? : Option OverflowEvidence :=
    match payload.firstOverflow? with
    | some first => some { cellPage := pageNumber, first, pages := full.pages, bytes := full.bytes }
    | none => none
  let state ← match chain? with
    | some chain => claimOverflowPages image limits pageNumber state chain.pages
    | none => pure state
  pure ({
    kind := payload.kind,
    length := payload.length,
    localLength := payload.localLength,
    localSpan := payload.localSpan,
    overflowPointerSpan? := payload.overflowPointerSpan?,
    firstOverflow? := payload.firstOverflow?,
    chain? := chain?,
    bytes := full.bytes }, state)

partial def readCells (image : File.Image) (limits : Limits) (page : PageView) :
    Nat → List CellView → State → Except Error (List CellEvidence × State)
  | _, [], state => pure ([], state)
  | index, cell :: cells, state => do
      let (payload?, state) ← match cell.payload? with
        | none => pure (none, state)
        | some payload =>
            let (evidence, state) ← readPayloadEvidence image limits page.number page.page payload state
            pure (some evidence, state)
      let evidence : CellEvidence := {
        index := index,
        kind := cell.kind,
        span := cell.span,
        headerSpan := cell.headerSpan,
        leftChild? := cell.leftChild?,
        rowid? := cell.rowid?,
        payload? := payload? }
      let (rest, state) ← readCells image limits page (index + 1) cells state
      pure (evidence :: rest, state)

def childrenOf (page : PageView) : Option (List Nat) :=
  if page.kind.isInterior then do
    let right ← page.header.rightChild?
    let lefts ← page.cells.mapM (·.leftChild?)
    pure (lefts ++ [right])
  else some []

mutual
partial def build (image : File.Image) (limits : Limits) (family : Integrity.LeafKind)
    (depth number : Nat) (state : State) : Except Error (PhysicalTree × State) := do
  if depth > limits.maxDepth then throwLimit (.depth number)
  let state ← claimPage image limits state number
  let page ← match readImagePage? image number with
    | some page => pure page
    | none => throwStructural (.pageLayout number)
  if page.kind.treeKind ≠ family then
    throwStructural (.mixedTreeKind number family page.kind.treeKind)
  let (cells, state) ← readCells image limits page 0 page.cells state
  let children ← match childrenOf page with
    | some children => pure children
    | none => throwStructural (.childShape number)
  let evidence : PageEvidence := {
    number := page.number,
    kind := page.kind,
    header := page.header,
    cells := cells,
    children := children,
    logical := page.logical }
  if page.kind.isInterior then
    let (childrenTrees, state) ← buildAll image limits family (depth + 1) children state
    pure (.node evidence childrenTrees, state)
  else
    pure (.leaf evidence, state)

partial def buildAll (image : File.Image) (limits : Limits) (family : Integrity.LeafKind)
    (depth : Nat) : List Nat → State → Except Error (List PhysicalTree × State)
  | [], state => pure ([], state)
  | number :: numbers, state => do
      let (tree, state) ← build image limits family depth number state
      let (trees, state) ← buildAll image limits family depth numbers state
      pure (tree :: trees, state)
end

/-- Assemble a whole b-tree rooted at `root` from an already parsed database
image.  The root page's wire kind selects the table/index family. -/
def assembleImage (image : File.Image) (root : Nat) (limits : Limits := {}) : Except Error Assembly := do
  requireClaimable image root
  if limits.maxDepth == 0 then throwLimit (.depth root)
  if limits.maxPages == 0 then throwLimit .pageLimit
  let rootPage ← match readImagePage? image root with
    | some page => pure page
    | none => throwStructural (.pageLayout root)
  let family := rootPage.kind.treeKind
  let (tree, _state) ← build image limits family 1 root { pages := [], overflowPages := 0 }
  pure {
    root := root,
    family := family,
    tree := tree,
    treeClaim := tree.treeClaim,
    overflowClaims := tree.overflowClaims }

/-- Parse a database image and assemble one root tree. -/
def assembleBytes (source : Bytes) (root : Nat) (limits : Limits := {}) : Except Error Assembly := do
  let image ← match File.parse? source with
    | some image => pure image
    | none => throwStructural (.pageLayout root)
  assembleImage image root limits

end Silmaril.Formats.Sqlite.BTree.Wire.Tree
