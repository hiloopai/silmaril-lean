module
public import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Defs

/-! Diagnostic continuation for one inverted rowid root leaf. Role candidates
are checked against a catalog derived from the rejected target. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.LeafOrder
open BTree.Wire.Tree (Assembly Limits)
open OwnerReport (Catalog Selection Slot Plan Groups)

structure Inversion where
  root : Nat
  cell : Nat
  rowid : Int64
  page : Nat := root
  deriving DecidableEq, Repr

def Inversion.message (x : Inversion) : String :=
  s!"Tree {x.root} page {x.page} cell {x.cell}: Rowid {x.rowid.toInt} out of order"

def atCell (r : Nat) (ids : Array Int64) (j : Nat) : Option Inversion := do
  let x ← ids[j]?
  let y ← ids[j + 1]?
  guard (x.toInt ≥ y.toInt)
  return ⟨r, j, x, r⟩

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

/-- Rejection evidence is reusable under a separate physical profile.
Only the default profile can enter the root-leaf producer. -/
abbrev Shape := File.Image → Assembly → Bool

/-- Pin every original root and family. Require failed rowid order on
the selected root and strict layout everywhere else. -/
def accepts (image : File.Image) (root : Nat) (prior : OwnerReport.Site) (a : Assembly)
    (shape : Shape := plain) : Bool :=
  a.root == prior.root && a.family == prior.family && shape image a &&
    (if a.root == root then a.family == .table && !WholeImage.rowidOrder a.entries
     else WholeImage.layoutOk image a)

/-- Evidence indexed by the declaration view alone. Each declared root is
reassembled on these bytes. There is no ReadTree for the inverted leaf. -/
structure Frame (c : Catalog) (bad : Fin c.size) (file : Bytes) (l : Limits) (shape : Shape := plain) where
  rejected : WholeImage.read file l = .error (.layout (c.get bad).root)
  free : Freelist.Evidence
  admitted : Freelist.admitBytes file = .ok free
  header : plainImage free = true
  schema : WholeImage.ReadTree free.image l
  first : schema.assembly.root = 1
  simple : plain free.image schema.assembly = true
  catalog : WholeImage.tableCells? schema.assembly = some (List.ofFn fun i => (c.get i).cell)
  tree : Fin c.size → Assembly
  loaded : ∀ i, WholeImage.rootOf? (c.get i).cell = some (c.get i).root ∧
    BTree.Wire.Tree.assembleImage free.image (c.get i).root l = .ok (tree i)
  layouts : ∀ i, accepts free.image (c.get bad).root (c.get i) (tree i) shape = true
  owned : WholeImage.checkOwnership free ((schema.assembly :: List.ofFn tree).map Assembly.treeClaim)
    ((schema.assembly :: List.ofFn tree).flatMap Assembly.overflowClaims)
    (WholeImage.edgesOf (schema.assembly :: List.ofFn tree)) = .ok ()

variable {c : Catalog} {bad : Fin c.size}

def Frame.trees {shape : Shape} (f : Frame c bad file l shape) := List.ofFn f.tree

/-- A position cannot be rebound to a different root by the caller. -/
structure Prepared (file : Bytes) (k : Nat) (l : Limits) (shape : Shape := plain) where
  catalog : Catalog
  bound : k < catalog.size
  evidence : Frame catalog ⟨k, bound⟩ file l shape

structure Loaded (image : File.Image) (l : Limits) where
  cell : Cell
  tree : Assembly
  rooted : WholeImage.rootOf? cell = some tree.root
  read : BTree.Wire.Tree.assembleImage image tree.root l = .ok tree

def load (image : File.Image) (l : Limits) (cell : Cell) : Except Stop (Loaded image l) :=
  match h : WholeImage.rootOf? cell with
  | none => .error .catalog
  | some r =>
    match hr : BTree.Wire.Tree.assembleImage image r l with
    | .error e => .error (.assembly e)
    | .ok t =>
      if he : t.root = r then .ok ⟨cell, t, he.symm ▸ h, he.symm ▸ hr⟩
      else .error .catalog

/-- Use only the target's strict layout stop, original catalog cells and
Wire evidence. Do not invoke a declaration supplier on failed preparation. -/
def prepareWith (shape : Shape) (file : Bytes) (k : Nat) (l : Limits) :
    Except Stop (Prepared file k l shape) := do
  match h : WholeImage.read file l with
  | .ok _ => throw .strictReadSucceeded
  | .error (.layout root) =>
    match hf : Freelist.admitBytes file with
    | .error e => throw (.physical (.admission e))
    | .ok free =>
      let schema ← (WholeImage.readTree free.image l 1).mapError Stop.physical
      if hg : plainImage free ∧ schema.assembly.root = 1 ∧ plain free.image schema.assembly then
        let decoded := WholeImage.tableCells? schema.assembly
        let some cells := decoded | throw .catalog
        let xs ← cells.mapM (load free.image l)
        let c : Catalog := ⟨xs.length, fun i =>
          let x := xs.get i
          ⟨x.cell, x.tree.root, x.tree.family⟩⟩
        let tree := fun i : Fin c.size => (xs.get i).tree
        if hb : k < c.size then
          let b := Fin.mk k hb
          if hr : (c.get b).root = root then
            if hc : decoded = some (List.ofFn fun i => (c.get i).cell) then
              if hl : ∀ i, accepts free.image (c.get b).root (c.get i) (tree i) shape = true then
                let trees := schema.assembly :: List.ofFn tree
                match ho : WholeImage.checkOwnership free (trees.map Assembly.treeClaim)
                    (trees.flatMap Assembly.overflowClaims) (WholeImage.edgesOf trees) with
                | .error e => throw (.physical e)
                | .ok () =>
                  let f : Frame c b file l shape :=
                    ⟨hr.symm ▸ h, free, hf, hg.1, schema, hg.2.1, hg.2.2, hc, tree,
                      fun i => ⟨(xs.get i).rooted, (xs.get i).read⟩, hl, ho⟩
                  return ⟨c, hb, f⟩
              else throw (.outside root)
            else throw .catalog
          else throw (.physical (.layout root))
        else throw .catalog
      else throw (.outside root)
  | .error why => throw (.physical why)

def prepare (file : Bytes) (k : Nat) (l : Limits := {}) : Except Stop (Prepared file k l) :=
  prepareWith plain file k l

/-- Transport only across equality of the full declaration views. -/
def Prepared.align (i : Fin c.size) (t : Prepared file i.val l) (h : t.catalog = c) :
    Frame c i file l := by
  rcases t with ⟨d, _, f⟩
  change d = c at h
  subst d
  assumption

def frame (s : WholeImage.Snapshot base bl) (bad : Slot s) (file : Bytes) (l : Limits) :
    Except Stop (Frame s bad file l) := do
  let t ← prepare file bad.val l
  if h : t.catalog = OwnerReport.catalogOf s then
    return Prepared.align (c := OwnerReport.catalogOf s) bad t h
  else throw .catalog

/-- Rebind every input of the existing producers, including all secondary
assemblies. No reference row, count or logical result is copied. -/
def groups (trees : Fin c.size → Assembly) (o : OwnerReport.Owner c) : Except OwnerReport.Stop Groups :=
  match o.storage with
  | .primary n => OwnerReport.primaryGroups n (trees o.pos)
  | .rowid d indexes =>
    let pairs := indexes.map fun i => (Resolved.indexDef i.decl.binding, trees i.pos)
    match WholeImage.projectTable pairs (Resolved.tableDef d, trees o.pos) with
    | .error why => .error (.producer why)
    | .ok t => OwnerReport.rowidGroups (Resolved.schemaOf [.table d]) t

structure Damage (a : Selection c) (bad : Fin c.size) (file : Bytes) (l : Limits) where
  evidence : Frame c bad file l
  ids : Array Int64
  cellOrder : ids? (evidence.tree bad) = some ids
  nonempty : inversions (evidence.tree bad).root ids ≠ []
  logical : List Groups
  produced : a.owners.mapM (groups evidence.tree) = .ok logical

def Damage.batch {a : Selection c} (d : Damage a bad file l) : Batch :=
  ⟨inversions (d.evidence.tree bad).root d.ids, OwnerReport.trace d.logical⟩

def finish (a : Selection c) (f : Frame c bad file l) :
    Except Stop (Damage a bad file l) := do
  let t := f.tree bad
  match hi : ids? t with
  | none => throw (.outside t.root)
  | some ids =>
    if hn : inversions t.root ids ≠ [] then
      match hp : a.owners.mapM (groups f.tree) with
      | .error why => throw (.producer why)
      | .ok gs => return ⟨f, ids, hi, hn, gs, hp⟩
    else throw (.outside t.root)

/-- The compatibility entry point additionally pins the supplied template. -/
def inspect (a : Plan s) (bad : Slot s) (file : Bytes) (l : Limits := {}) :
    Except Stop (Damage a.selection bad file l) := do
  let f ← frame s bad file l
  finish a.selection f

/-- A complete damage observation. The declarations are bound to the
rejected target. There is no accepted-image or clean branch. -/
structure Observation (file : Bytes) (k : Nat) (l : Limits) where
  catalog : Catalog
  bound : k < catalog.size
  roles : Selection catalog
  damage : Damage roles ⟨k, bound⟩ file l

def Observation.batch {k : Nat} (x : Observation file k l) : Batch := x.damage.batch

abbrev Supply := (c : Catalog) → Except OwnerReport.Stop (List (OwnerReport.Owner c))

/-- Propose roles only after preparing the rejected bytes. Only a full,
catalog-checked schedule with complete producers returns an observation. -/
def inspectTarget (file : Bytes) (k : Nat) (supply : Supply) (l : Limits := {}) :
    Except Stop (Observation file k l) := do
  let t ← prepare file k l
  let os ← (supply t.catalog).mapError Stop.producer
  let a ← (OwnerReport.select t.catalog os).mapError Stop.producer
  let d ← finish a t.evidence
  return ⟨t.catalog, t.bound, a, d⟩

end Silmaril.Formats.Sqlite.Integrity.LeafOrder
