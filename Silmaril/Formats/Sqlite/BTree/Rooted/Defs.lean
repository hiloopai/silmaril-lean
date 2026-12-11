module

public import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs

/-! Assemble a rooted subset of a page source into the existing annotated
tree. The page relation includes payload reconstruction at the given ID. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Rooted

open Wire.Tree

/-- Canonical order for ownership accounting. First the B-tree preorder,
then chain pages in cell traversal order, in link order within each chain. -/
def footprint (tree : PhysicalTree) : List Nat :=
  tree.pages ++ tree.overflowClaims.flatMap (·.pages)

/-- The tree carries page IDs and full annotations. A node has one child
per cell followed by the rightmost child, in pointer order. -/
inductive Linked : PhysicalTree → Prop
  | leaf {p : PageEvidence} (kind : p.kind.isInterior = false) (ends : p.children = []) :
      Linked (.leaf p)
  | node {p : PageEvidence} {children : List PhysicalTree}
      (kind : p.kind.isInterior = true)
      (links : p.cells.map (·.leftChild?) ++ [p.header.rightChild?] = p.children.map some)
      (roots : children.map PhysicalTree.number = p.children)
      (below : ∀ child ∈ children, Linked child) : Linked (.node p children)

/-- Finite structural check of child IDs, independent of the page source. -/
def linksOk : PhysicalTree → Bool
  | .leaf p => !p.kind.isInterior && p.children.isEmpty
  | .node p children =>
    p.kind.isInterior &&
    decide (p.cells.map (·.leftChild?) ++ [p.header.rightChild?] = p.children.map some) &&
    decide (children.map PhysicalTree.number = p.children) &&
    (children.map linksOk).all id

/-- Keep overflow ownership attached to the originating page. The wire
reader checks the actual split formula, pointer bytes and chain termination. -/
def Attached (number : Nat) (payload : PayloadEvidence) : Prop :=
  payload.bytes.length = payload.length ∧
  match payload.chain? with
  | none => payload.localLength = payload.length ∧ payload.firstOverflow? = none
  | some chain =>
    payload.localLength < payload.length ∧ chain.cellPage = number ∧
    payload.firstOverflow? = some chain.first ∧ chain.pages.head? = some chain.first ∧
    chain.bytes = payload.bytes

instance (number : Nat) (payload : PayloadEvidence) : Decidable (Attached number payload) := by
  unfold Attached
  split <;> infer_instance

/-- Conditions on a candidate assembly that require no access to the source. -/
@[mk_iff] structure Layout (root : Nat) (a : Assembly) : Prop where
  selected : a.root = root
  rooted : a.tree.number = root
  links : linksOk a.tree = true
  family : ∀ p ∈ a.tree.pagesEvidence, p.kind.treeKind = a.family
  roles : ∀ p ∈ a.tree.pagesEvidence, ∀ c ∈ p.cells,
    c.kind = p.kind ∧ (cellEntry? c).isSome ∧ ∀ payload ∈ c.payload?.toList, Attached p.number payload
  treeClaim : a.treeClaim = a.tree.treeClaim
  chains : a.overflowClaims = a.tree.overflowClaims
  positive : ∀ n ∈ footprint a.tree, 0 < n
  distinct : (footprint a.tree).Nodup

instance (root : Nat) (a : Assembly) : Decidable (Layout root a) :=
  decidable_of_iff _ (layout_iff root a).symm

/-- `covered` includes overflow. The page relation must account for the
header, spans, page role and full reconstructed payloads in one source. -/
structure Assembles (atPage : Nat → PageEvidence → Prop) (root : Nat)
    (covered : Nat → Prop) (a : Assembly) : Prop extends Layout root a where
  reads : ∀ p ∈ a.tree.pagesEvidence, atPage p.number p
  covers : ∀ n, covered n ↔ n ∈ footprint a.tree

end Silmaril.Formats.Sqlite.BTree.Rooted
