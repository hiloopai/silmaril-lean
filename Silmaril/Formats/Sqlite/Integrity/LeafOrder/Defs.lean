module
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Defs

/-! Diagnostic continuation for one inverted rowid root leaf. The template
supplies a checked catalog and scan order. All trees are read on the target. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.LeafOrder
open BTree.Wire.Tree (Assembly Limits)
open OwnerReport (Slot Plan Groups)

structure Inversion where
  root : Nat
  cell : Nat
  rowid : Int64
  deriving DecidableEq, Repr

def Inversion.message (x : Inversion) : String :=
  s!"Tree {x.root} page {x.root} cell {x.cell}: Rowid {x.rowid.toInt} out of order"

def atCell (r : Nat) (ids : Array Int64) (j : Nat) : Option Inversion := do
  let x ← ids[j]?
  let y ← ids[j + 1]?
  guard (x.toInt ≥ y.toInt)
  return ⟨r, j, x⟩

/-- The last rowid can equal the initial signed maximum. Each subsequent
comparison uses the immediate right neighbor, even after an error. -/
def inversions (r : Nat) (ids : Array Int64) : List Inversion :=
  (List.range (ids.size - 1)).reverse.filterMap (atCell r ids)

structure Batch where
  physical : List Inversion
  logical : List Report.Issue
  deriving DecidableEq, Repr

def Batch.atoms (b : Batch) : List (Sum Inversion Report.Issue) :=
  b.physical.map Sum.inl ++ b.logical.map Sum.inr

/-- Raw remaining slots. Zero here really means zero. -/
def Batch.cap (n : Nat) (b : Batch) : Batch :=
  ⟨b.physical.take n, b.logical.take (n - b.physical.length)⟩

def physicalRows (xs : List Inversion) : List String :=
  if xs.isEmpty then []
  else ["*** in database main ***\n" ++ String.intercalate "\n" (xs.map Inversion.message)]

/-- This observer cannot issue a clean verdict. Even an empty raw slice
renders no rows. -/
def Batch.render (b : Batch) : List String :=
  physicalRows b.physical ++ b.logical.map Report.Issue.message

def Batch.observe (p : Profile) (m : Report.Budget) (b : Batch) : Batch :=
  let all := { b with logical := Report.project p b.logical }
  match m with
  | .unlimited => all
  | .limited n => all.cap (Report.effective n)

inductive Stop where
  | strictReadSucceeded
  | physical (why : WholeImage.Stop)
  | catalog
  | assembly (why : BTree.Wire.Tree.Error)
  | outside (root : Nat)
  | producer (why : OwnerReport.Stop)
  deriving DecidableEq, Repr

/-- All trees must be ordinary single leaves. No freeblocks, fragments,
overflow or skipped cells. The cell numbers are pointer-array positions. -/
def plain (image : File.Image) (a : Assembly) : Bool :=
  match a.tree with
  | .node .. => false
  | .leaf p =>
    p.number == a.root && p.kind.treeKind == a.family && !p.kind.isInterior &&
    a.treeClaim.root == a.root && a.overflowClaims.isEmpty &&
    p.header.firstFreeblock == 0 && p.header.fragmented == 0 &&
    WholeImage.pageCovered image a.root p &&
    a.entries.length == p.header.cellCount && p.cells.length == p.header.cellCount &&
    p.cells.zipIdx.all fun (c, j) =>
      c.index == j && c.kind == p.kind &&
      ((c.payload?.bind (·.bytes.head?)).any (fun h => h.toNat ≥ 2))

def ids? (a : Assembly) : Option (Array Int64) := do
  let .leaf p := a.tree | none
  guard (p.kind == .tableLeaf)
  let ids ← p.cells.mapM (·.rowid?)
  guard (decide ids.Nodup)
  return ids.toArray

variable {base file : Bytes} {bl l : Limits} {s : WholeImage.Snapshot base bl}

def plainImage (e : Freelist.Evidence) : Bool :=
  WholeImage.headerOk e.image && !e.image.header.autoVacuum &&
    e.image.header.reserved == 0 && e.trunks.isEmpty && e.leaves.isEmpty

/-- Check the original root and family. Exactly one layout differs from a
strict ReadTree, and on it the only omitted obligation is rowid order. -/
def accepts (image : File.Image) (root : Nat) (prior a : Assembly) : Bool :=
  a.root == prior.root && a.family == prior.family && plain image a &&
    (if a.root == root then a.family == .table && !WholeImage.rowidOrder a.entries
     else WholeImage.layoutOk image a)

/-- Evidence about rejected bytes. No ReadTree for the inverted root and
no target Snapshot. The template is used only for catalog slots and roles. -/
structure Frame (s : WholeImage.Snapshot base bl) (bad : Slot s) (file : Bytes) (l : Limits) where
  rejected : WholeImage.read file l = .error (.layout (OwnerReport.tree s bad).root)
  free : Freelist.Evidence
  admitted : Freelist.admitBytes file = .ok free
  header : plainImage free = true
  schema : WholeImage.ReadTree free.image l
  first : schema.assembly.root = 1
  simple : plain free.image schema.assembly = true
  catalog : WholeImage.tableCells? schema.assembly = some (s.forest.objects.map Prod.fst)
  trees : List Assembly
  loaded : s.forest.objects.mapM (fun slot =>
    BTree.Wire.Tree.assembleImage free.image slot.2.assembly.root l) = .ok trees
  size : trees.length = s.forest.objects.length
  layouts : ∀ i : Slot s, accepts free.image (OwnerReport.tree s bad).root
    (OwnerReport.tree s i) (trees.get (Fin.cast size.symm i)) = true
  owned : WholeImage.checkOwnership free ((schema.assembly :: trees).map Assembly.treeClaim)
    ((schema.assembly :: trees).flatMap Assembly.overflowClaims) (WholeImage.edgesOf (schema.assembly :: trees)) = .ok ()

variable {bad : Slot s}

def Frame.tree (f : Frame s bad file l) (i : Slot s) : Assembly :=
  f.trees.get (Fin.cast f.size.symm i)

def frame (s : WholeImage.Snapshot base bl) (bad : Slot s) (file : Bytes) (l : Limits) :
    Except Stop (Frame s bad file l) := do
  let root := (OwnerReport.tree s bad).root
  match h : WholeImage.read file l with
  | .ok _ => throw .strictReadSucceeded
  | .error why =>
    if hr : why = .layout root then
      match hf : Freelist.admitBytes file with
      | .error e => throw (.physical (.admission e))
      | .ok free =>
        let schema ← (WholeImage.readTree free.image l 1).mapError Stop.physical
        if hg : plainImage free ∧ schema.assembly.root = 1 ∧ plain free.image schema.assembly then
          if hc : WholeImage.tableCells? schema.assembly = some (s.forest.objects.map Prod.fst) then
            match ha : s.forest.objects.mapM (fun slot =>
                BTree.Wire.Tree.assembleImage free.image slot.2.assembly.root l) with
            | .error e => throw (.assembly e)
            | .ok ts =>
              if hs : ts.length = s.forest.objects.length then
                if hl : ∀ i : Slot s, accepts free.image root (OwnerReport.tree s i)
                    (ts.get (Fin.cast hs.symm i)) = true then
                  let trees := schema.assembly :: ts
                  match ho : WholeImage.checkOwnership free (trees.map Assembly.treeClaim)
                      (trees.flatMap Assembly.overflowClaims) (WholeImage.edgesOf trees) with
                  | .error e => throw (.physical e)
                  | .ok () => return ⟨hr ▸ h, free, hf, hg.1, schema, hg.2.1, hg.2.2, hc, ts, ha, hs, hl, ho⟩
                else throw (.outside root)
              else throw .catalog
          else throw .catalog
        else throw (.outside root)
    else throw (.physical why)

/-- Rebind every input of the existing producers, including all secondary
assemblies. No reference row, count or logical result is copied. -/
def groups (trees : Slot s → Assembly) (o : OwnerReport.Owner s) : Except OwnerReport.Stop Groups :=
  match o.storage with
  | .primary n => OwnerReport.primaryGroups n (trees o.pos)
  | .rowid d indexes =>
    let pairs := indexes.map fun i => (Resolved.indexDef i.decl.binding, trees i.pos)
    match WholeImage.projectTable pairs (Resolved.tableDef d, trees o.pos) with
    | .error why => .error (.producer why)
    | .ok t => OwnerReport.rowidGroups (Resolved.schemaOf [.table d]) t

structure Damage (a : Plan s) (bad : Slot s) (file : Bytes) (l : Limits) where
  evidence : Frame s bad file l
  ids : Array Int64
  cellOrder : ids? (evidence.tree bad) = some ids
  nonempty : inversions (evidence.tree bad).root ids ≠ []
  logical : List Groups
  produced : a.owners.mapM (groups evidence.tree) = .ok logical

def Damage.batch {a : Plan s} (d : Damage a bad file l) : Batch :=
  ⟨inversions (d.evidence.tree bad).root d.ids, OwnerReport.trace d.logical⟩

def inspect (a : Plan s) (bad : Slot s) (file : Bytes) (l : Limits := {}) :
    Except Stop (Damage a bad file l) := do
  let f ← frame s bad file l
  let t := f.tree bad
  match hi : ids? t with
  | none => throw (.outside t.root)
  | some ids =>
    if hn : inversions t.root ids ≠ [] then
      match hp : a.owners.mapM (groups f.tree) with
      | .error why => throw (.producer why)
      | .ok gs => return ⟨f, ids, hi, hn, gs, hp⟩
    else throw (.outside t.root)

end Silmaril.Formats.Sqlite.Integrity.LeafOrder
