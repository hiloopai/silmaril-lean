module
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! Pointer-map agreement with caller-supplied whole-image claims. Tree and
overflow traversal remain the caller's responsibility. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.PointerMap

structure Edge where
  parent : Nat
  child : Nat
  deriving DecidableEq, Repr

/-- Only the lists at claimed roots are consulted. -/
abbrev Edges := Nat → List Edge

/-- Children may be listed in a different order from the flat claim.
A parent must already be reachable when its child is introduced. -/
def Linked (tree : Ownership.TreeClaim) (links : List Edge) : Prop :=
  (links.map Edge.child).Perm tree.pages ∧
    ∀ pair ∈ links.zipIdx, pair.1.parent = tree.root ∨
      pair.1.parent ∈ (links.take pair.2).map Edge.child

instance (tree : Ownership.TreeClaim) (links : List Edge) : Decidable (Linked tree links) := by
  unfold Linked; infer_instance

def WellLinked (claims : Ownership.Claims) (edges : Edges) : Prop :=
  1 ∈ claims.trees.map (·.root) ∧
    (∀ tree ∈ claims.trees, Linked tree (edges tree.root)) ∧
    ∀ chain ∈ claims.chains, chain.pages ≠ [] ∧
      ∃ tree ∈ claims.trees, chain.cell ∈ tree.root :: tree.pages

instance (claims : Ownership.Claims) (edges : Edges) : Decidable (WellLinked claims edges) := by
  unfold WellLinked; infer_instance

def largestRoot (claims : Ownership.Claims) : Nat :=
  (claims.trees.map (·.root)).foldl max 0

structure Expected where
  page : Nat
  entry : File.PointerEntry
  deriving DecidableEq, Repr

def chainEntries (kind : File.PointerKind) (parent : Nat) : List Nat → List Expected
  | [] => []
  | page :: rest => ⟨page, ⟨kind, parent⟩⟩ :: chainEntries .nextOverflow page rest

def treeEntries (edges : Edges) (tree : Ownership.TreeClaim) : List Expected :=
  ⟨tree.root, ⟨.root, 0⟩⟩ ::
    (edges tree.root).map fun e => ⟨e.child, ⟨.btreeChild, e.parent⟩⟩

/-- Page 1 has no stored entry. Keeping its root here simplifies comparison
with the ownership partition. -/
def expected (claims : Ownership.Claims) (edges : Edges) : List Expected :=
  ((claims.freelist.trunks ++ claims.freelist.leaves).map fun p => ⟨p, ⟨.free, 0⟩⟩) ++
  claims.trees.flatMap (treeEntries edges) ++
  claims.chains.flatMap (fun c => chainEntries .firstOverflow c.cell c.pages)

def Expected.Matches (image : File.Image) (e : Expected) : Prop :=
  e.page ≠ 1 → File.pointerEntry? image e.page = some e.entry

instance (image : File.Image) (e : Expected) : Decidable (e.Matches image) := by
  unfold Expected.Matches; infer_instance

/-- Evidence about this image relative to the supplied roots, child edges
and ordered chains. No b-tree page or schema is decoded here. -/
structure Agrees (image : File.Image) (claims : Ownership.Claims) (edges : Edges) : Prop where
  admitted : (Ownership.Frame.ofImage image).Admitted
  autoVacuum : image.header.autoVacuum = true
  exact : Ownership.Exact (Ownership.Frame.ofImage image) claims
  freelist : (File.freelist? image).map Ownership.FreelistClaim.ofFile = some claims.freelist
  linked : WellLinked claims edges
  largest : largestRoot claims = image.header.largestRoot
  entries : ∀ e ∈ expected claims edges, e.Matches image

/-- These are evidence failures. In particular, missing or incorrect caller
links do not establish corruption of the source. -/
inductive Problem where
  | classification (prior : Ownership.Verdict)
  | freelist
  | links
  | largest (claimed header : Nat)
  | entry (wanted : Expected) (observed : Option File.PointerEntry)
  deriving DecidableEq, Repr

/-- Continue only at the existing classifier's pointer-map gap. This does
not change its answer or either integrity profile. -/
def checkClaims (image : File.Image) (claims : Ownership.Claims) (edges : Edges) :
    Except Problem Unit :=
  let prior := Ownership.classify (Ownership.Frame.ofImage image) claims
  if prior ≠ .unsupported .pointerMapEntries then .error (.classification prior)
  else if (File.freelist? image).map Ownership.FreelistClaim.ofFile ≠ some claims.freelist then
    .error .freelist
  else if ¬WellLinked claims edges then .error .links
  else if largestRoot claims ≠ image.header.largestRoot then
    .error (.largest (largestRoot claims) image.header.largestRoot)
  else match (expected claims edges).find? (fun e => decide (¬e.Matches image)) with
    | none => .ok ()
    | some e => .error (.entry e (File.pointerEntry? image e.page))

end Silmaril.Formats.Sqlite.Integrity.PointerMap
