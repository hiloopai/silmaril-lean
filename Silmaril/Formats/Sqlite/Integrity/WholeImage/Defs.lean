module
public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
public import Silmaril.Formats.Sqlite.Integrity.Freelist.Defs
public import Silmaril.Formats.Sqlite.Integrity.PointerMap.Defs
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Silmaril.Formats.Sqlite.Record.Defs

/-! Whole-image evidence using the shared tree, overflow and freelist readers.
The physical stage knows roots, page families and links. Logical interpretation
is a separate stage. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.WholeImage

open BTree.Wire.Tree (Assembly Limits PageEvidence PhysicalTree)

inductive Stop where
  | admission (reason : Freelist.Refusal)
  | header
  | catalog
  | tree (root : Nat) (reason : BTree.Wire.Tree.Error)
  | layout (root : Nat)
  | ownership (prior : Ownership.Verdict)
  | pointerMap (problem : PointerMap.Problem)
  | unsupported (reason : String)
  | disagreement
  deriving DecidableEq, Repr

/-- Project forward links, including each rightmost child. Never infer a
parent by reading its pointer-map entry. -/
def parentEdges (a : Assembly) : List PointerMap.Edge :=
  a.tree.pagesEvidence.flatMap fun p => p.children.map fun n => ⟨p.number, n⟩

def edgesOf (trees : List Assembly) : PointerMap.Edges := fun root =>
  ((trees.find? (fun a => a.root == root)).map parentEdges).getD []

/-- Low-level seam for mixed traversal callers. The caller owes completeness
and same-image provenance of the supplied trees, chains and edges. -/
def checkOwnership (free : Freelist.Evidence) (trees : List Ownership.TreeClaim)
    (chains : List Ownership.ChainClaim) (edges : PointerMap.Edges) : Except Stop Unit :=
  let claims := free.claimsWith trees chains
  if free.image.header.autoVacuum then
    (PointerMap.checkClaims free.image claims edges).mapError Stop.pointerMap
  else
    let prior := Ownership.classify (.ofImage free.image) claims
    if prior = .owned then .ok () else .error (.ownership prior)

/-- Uniform leaf depth on the assembled tree, counting the root as one level. -/
def height? : Nat → PhysicalTree → Option Nat
  | 0, _ => none
  | _ + 1, .leaf _ => some 1
  | k + 1, .node _ children => do
    let heights ← children.mapM (height? k)
    let h ← heights.head?
    guard (heights.all (· == h))
    return h + 1

def pageCovered (image : File.Image) (root : Nat) (p : PageEvidence) : Bool :=
  match image.usablePage? p.number with
  | none => false
  | some page =>
    let h := p.header
    let spans := p.cells.toArray.map fun c => { start := c.span.start, stop := c.span.stop }
    (h.cellCount != 0 || (p.number == root && (!p.kind.isInterior || root == 1))) &&
      (h.pointerArraySpan p.number).stop ≤ h.contentStart && h.contentStart ≤ page.length &&
      BTree.Rowid.checkSpace page h.contentStart h.firstFreeblock h.fragmented spans

/-- Table separators participate in ordering but never count as records.
Secondary index comparisons require the logical catalog. -/
def rowidOrder (entries : List BTree.Wire.Tree.Entry) : Bool :=
  let keys := entries.filterMap fun
    | .tableRow id _ => some (Tree.Entry.row id.toInt)
    | .tableSeparator id => some (Tree.Entry.separator id.toInt)
    | .indexRecord _ => none
  keys.length == entries.length &&
    adjacentOk (fun a b => decide (Tree.Entry.Step a b))
      (keys ++ [.separator Tree.largestInt64])

def layoutOk (image : File.Image) (a : Assembly) : Bool :=
  let pages := a.tree.pagesEvidence
  let entries := a.entries
  a.treeClaim.root == a.root &&
    (height? Tree.maxLevels a.tree).isSome && pages.all (pageCovered image a.root) &&
    entries.length == (pages.map (·.header.cellCount)).sum &&
    match a.family with
    | .table => rowidOrder entries
    | .index => entries.all fun | .indexRecord _ => true | _ => false

/-- Reader provenance and additional layout checks on the very same assembly. -/
structure ReadTree (image : File.Image) (limits : Limits) where
  assembly : Assembly
  read : BTree.Wire.Tree.assembleImage image assembly.root limits = .ok assembly
  layout : layoutOk image assembly = true

def readTree (image : File.Image) (limits : Limits) (root : Nat) :
    Except Stop (ReadTree image limits) :=
  match h : BTree.Wire.Tree.assembleImage image root limits with
  | .error why => .error (.tree root why)
  | .ok a =>
    if hr : a.root = root then
      if hl : layoutOk image a then .ok ⟨a, hr.symm ▸ h, hl⟩
      else .error (.layout root)
    else .error (.layout root)

/-- Logical cells only. Size and offset are unused by the row and catalog
predicates. Physical spans remain in the assembly. -/
def tableCells? (a : Assembly) : Option (List Cell) := do
  guard (a.family == .table)
  let groups ← a.entries.mapM fun
    | .tableSeparator _ => some []
    | .tableRow id raw => do
      let fields ← Record.decode? .utf8 (Bytes.ofList raw)
      return [Cell.mk 0 0 raw.length (some id) (fields.toList.map some)]
    | .indexRecord _ => none
  return groups.flatten

/-- Physical root selection can retain an automatic index with NULL SQL.
Only rooted ordinary catalog rows are in this slice. -/
def rootOf? (cell : Cell) : Option Nat := do
  let [.text kind, .text _, .text _, .integer root, sql] := cell.record | none
  guard ((kind == "table" || kind == "index") && root.toInt > 1)
  guard (Integrity.Value.isText sql || (kind == "index" && sql == .null))
  return root.toInt.toNat

structure Forest (image : File.Image) (limits : Limits) where
  schema : ReadTree image limits
  objects : List (Cell × ReadTree image limits)
  schemaRoot : schema.assembly.root = 1
  complete : tableCells? schema.assembly = some (objects.map Prod.fst)
  roots : ∀ obj ∈ objects, rootOf? obj.1 = some obj.2.assembly.root

def Forest.trees {image : File.Image} {limits : Limits} (f : Forest image limits) : List Assembly :=
  f.schema.assembly :: f.objects.map (·.2.assembly)

def load (image : File.Image) (limits : Limits) : Except Stop (Forest image limits) := do
  let schema ← readTree image limits 1
  let some cells := tableCells? schema.assembly | throw .catalog
  let objects ← cells.mapM fun cell => do
    let some root := rootOf? cell | throw .catalog
    let tree ← readTree image limits root
    return (cell, tree)
  if h : schema.assembly.root = 1 ∧ tableCells? schema.assembly = some (objects.map Prod.fst) ∧
      ∀ obj ∈ objects, rootOf? obj.1 = some obj.2.assembly.root then
    return ⟨schema, objects, h.1, h.2.1, h.2.2⟩
  else throw .catalog

/-- The shared readers use usable page size. Decline opaque reserve metadata. -/
def zeroTails (image : File.Image) : Bool :=
  image.header.reserved == 0 || (List.range' 1 image.pageCount).all fun n =>
    match (image.page? n).bind (fun p => p.sub? image.header.usableSize image.header.reserved) with
    | some tail => decide (ByteRule.zero.Allows tail.materialize.toList)
    | none => false

/-- Closed rollback-journal snapshots only. The caller must exclude hot
journals and concurrent changes. Reserve metadata is outside this slice. -/
def headerOk (image : File.Image) : Bool :=
  let h := image.header
  h.readVersion == 1 && h.writeVersion == 1 && h.schemaFormat == 4 &&
    h.encoding == .utf8 && h.pageCountValid && zeroTails image &&
    image.pageCount == image.physicalPageCount

structure Snapshot (file : Bytes) (limits : Limits) where
  free : Freelist.Evidence
  admitted : Freelist.admitBytes file = .ok free
  header : headerOk free.image = true
  forest : Forest free.image limits
  checked : checkOwnership free (forest.trees.map Assembly.treeClaim)
    (forest.trees.flatMap Assembly.overflowClaims) (edgesOf forest.trees) = .ok ()

def Snapshot.claims {file : Bytes} {limits : Limits} (s : Snapshot file limits) : Ownership.Claims :=
  s.free.claimsWith (s.forest.trees.map Assembly.treeClaim) (s.forest.trees.flatMap Assembly.overflowClaims)

/-- Derive roots from page 1, assemble each tree once and check complete
ownership. Success carries no logical index verdict. -/
def read (file : Bytes) (limits : Limits := {}) : Except Stop (Snapshot file limits) :=
  match h : Freelist.admitBytes file with
  | .error why => .error (.admission why)
  | .ok free =>
    if hg : headerOk free.image then
      match load free.image limits with
      | .error why => .error why
      | .ok f =>
        match ho : checkOwnership free (f.trees.map Assembly.treeClaim)
            (f.trees.flatMap Assembly.overflowClaims) (edgesOf f.trees) with
        | .error why => .error why
        | .ok () => .ok (Snapshot.mk (file := file) (limits := limits) free h hg f ho)
    else .error .header

end Silmaril.Formats.Sqlite.Integrity.WholeImage
