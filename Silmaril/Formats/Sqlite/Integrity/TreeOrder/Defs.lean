module
public import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Defs

/-! Diagnostic continuation on one branched rowid root. The only
permitted order failures are strict descents inside distinct-key leaves. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.TreeOrder
open BTree.Wire.Tree (Assembly Limits PhysicalTree PageEvidence CellEvidence)
open LeafOrder (Inversion Batch)

/-- Leaf pointer order, including a first key even when it is not the minimum. -/
structure Run where
  page : Nat
  first : Int64
  rest : List Int64
  deriving DecidableEq, Repr

def Run.ids (b : Run) := b.first :: b.rest

def Run.last (b : Run) := b.ids.getLast (by simp [Run.ids])

def Run.issues (b : Run) (root : Nat) : List Inversion :=
  (LeafOrder.inversions root b.ids.toArray).map fun i => { i with page := b.page }

inductive Visit where
  | leaf (keys : Run)
  | separator (page cell : Nat) (key : Int64)
  deriving DecidableEq, Repr

def Visit.ids : Visit → List Int64
  | .leaf b => b.ids
  | .separator .. => []

def Visit.keys : Visit → List Tree.Entry
  | .leaf b => b.ids.map (fun x => .row x.toInt)
  | .separator _ _ x => [.separator x.toInt]

def key? : BTree.Wire.Tree.Entry → Option Tree.Entry
  | .tableRow x _ => some (.row x.toInt)
  | .tableSeparator x => some (.separator x.toInt)
  | .indexRecord _ => none

/-- Uniform depth, complete spatial coverage and one entry per pointer.
Interior rowid cells have children instead of payloads. -/
def pageOk (image : File.Image) (root : Nat) (p : PageEvidence) : Bool :=
  p.header.firstFreeblock == 0 && p.header.fragmented == 0 &&
    WholeImage.pageCovered image root p && p.header.cellCount == p.cells.length &&
    p.cells.zipIdx.all fun (c, j) =>
      c.index == j && c.kind == p.kind &&
      if p.kind.isInterior then c.payload?.isNone
      else c.leftChild?.isNone && (c.payload?.bind (·.bytes.head?)).any (fun h => h.toNat ≥ 2)

def branched (image : File.Image) (a : Assembly) : Bool :=
  let pages := a.tree.pagesEvidence
  a.tree.number == a.root && a.treeClaim.root == a.root && a.overflowClaims.isEmpty &&
    (WholeImage.height? Tree.maxLevels a.tree).any (· > 1) &&
    pages.all (pageOk image a.root) && a.entries.length == (pages.map (·.header.cellCount)).sum

/-- All other roots keep the single-leaf profile. Page 1 is checked separately. -/
def shape (image : File.Image) (a : Assembly) : Bool :=
  if a.family == .table && !WholeImage.rowidOrder a.entries then branched image a
  else LeafOrder.plain image a

mutual
/-- Project the original tree in forward order, retaining separator sites.
Check every child against the Wire pointers. Never skip a missing key. -/
def route? : PhysicalTree → Option (List Visit)
  | .leaf p => do
    guard (p.kind == .tableLeaf && p.children.isEmpty && p.header.rightChild?.isNone)
    let x :: xs ← p.cells.mapM (·.rowid?) | none
    guard (decide (x :: xs).Nodup)
    return [.leaf ⟨p.number, x, xs⟩]
  | .node p children => do
    guard (p.kind == .tableInterior && children.map PhysicalTree.number == p.children)
    let right ← p.header.rightChild?
    between? p.number right children p.cells

def between? (page right : Nat) : List PhysicalTree → List CellEvidence → Option (List Visit)
  | [t], [] => if t.number = right then route? t else none
  | t :: ts, c :: cs => do
    guard (c.leftChild? == some t.number)
    let k ← c.rowid?
    let left ← route? t
    let rest ← between? page right ts cs
    return left ++ .separator page c.index k :: rest
  | _, _ => none
end

/-- Open lower and closed upper bound. Check every key, even those
hidden from a parent by the return of an unsorted child's first key. -/
def Run.Within (b : Run) (lo hi : Int) : Prop :=
  ∀ x ∈ b.ids, lo < x.toInt ∧ x.toInt ≤ hi

instance (b : Run) (lo hi : Int) : Decidable (b.Within lo hi) :=
  decidable_of_iff (b.ids.all (fun x => decide (lo < x.toInt ∧ x.toInt ≤ hi)) = true)
    (by simp [Run.Within])

def floorKey : Int := -(2^63) - 1

def ranges (lo : Int) : List Visit → Bool
  | [.leaf b] => decide (b.Within lo Tree.largestInt64)
  | .leaf b :: .separator _ _ k :: rest => decide (b.Within lo k.toInt) && ranges k.toInt rest
  | _ => false

def Visit.issues (root : Nat) : Visit → List Inversion
  | .leaf b => b.issues root
  | .separator .. => []

def schedule (root : Nat) (vs : List Visit) := vs.reverse.flatMap (Visit.issues root)

/-- Recursive maxKey bookkeeping on a complete itinerary. A failing
boundary has no continuation here. Return the first key, not a sorted min. -/
def boundaries? (root : Nat) : List Visit → Option (Int × List Inversion)
  | [] => some (Tree.largestInt64, [])
  | v :: vs => do
    let (bound, issues) ← boundaries? root vs
    match v with
    | .leaf b =>
      guard (b.last.toInt ≤ bound)
      return (b.first.toInt, issues ++ b.issues root)
    | .separator _ _ k =>
      guard (k.toInt < bound)
      return (k.toInt, issues)

inductive Stop where
  | base (why : LeafOrder.Stop)
  | traversal
  | interval
  | projection
  | noInversion
  deriving DecidableEq, Repr

/-- The itinerary is diagnostic only. Row producers use the original
assembly after all separator, visitation and projection checks succeed. -/
structure Walk (a : Assembly) where
  visits : List Visit
  traversed : route? a.tree = some visits
  interval : ranges floorKey visits = true
  forward : a.entries.mapM key? = some (visits.flatMap Visit.keys)
  nonempty : schedule a.root visits ≠ []

def walk (a : Assembly) : Except Stop (Walk a) :=
  match h : route? a.tree with
  | none => .error .traversal
  | some vs =>
    if hr : ranges floorKey vs then
      if hf : a.entries.mapM key? = some (vs.flatMap Visit.keys) then
        if he : schedule a.root vs ≠ [] then .ok ⟨vs, h, hr, hf, he⟩
        else .error .noInversion
      else .error .projection
    else .error .interval

structure Observation (file : Bytes) (k : Nat) (l : Limits) where
  prepared : LeafOrder.Prepared file k l shape
  path : Walk (prepared.evidence.tree ⟨k, prepared.bound⟩)
  roles : OwnerReport.Selection prepared.catalog
  logical : List OwnerReport.Groups
  produced : roles.owners.mapM (LeafOrder.groups prepared.evidence.tree) = .ok logical

variable {file : Bytes} {k : Nat} {l : Limits}

def Observation.tree (x : Observation file k l) := x.prepared.evidence.tree ⟨k, x.prepared.bound⟩

def Observation.batch (x : Observation file k l) : Batch :=
  ⟨schedule x.tree.root x.path.visits, OwnerReport.trace x.logical⟩

def inspectTarget (file : Bytes) (k : Nat) (supply : LeafOrder.Supply) (l : Limits := {}) :
    Except Stop (Observation file k l) := do
  let t ← (LeafOrder.prepareWith shape file k l).mapError Stop.base
  let w ← walk (t.evidence.tree ⟨k, t.bound⟩)
  let os ← (supply t.catalog).mapError (Stop.base ∘ LeafOrder.Stop.producer)
  let a ← (OwnerReport.select t.catalog os).mapError (Stop.base ∘ LeafOrder.Stop.producer)
  match h : a.owners.mapM (LeafOrder.groups t.evidence.tree) with
  | .error why => throw (.base (.producer why))
  | .ok gs => return ⟨t, w, a, gs, h⟩

end Silmaril.Formats.Sqlite.Integrity.TreeOrder
