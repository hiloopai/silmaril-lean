module
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs
public import Silmaril.Formats.Sqlite.Integrity.Tree.Thms

/-! # The structural traversals equal the well-founded ones, and `certify` is sound -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity (Header Cell LeafAt pageView? adjacentOk adjacentOk_iff
  SchemaCellSupported indexesOf tablesOf)
open Silmaril.Formats.Sqlite.Integrity.Integrated
open Silmaril.Formats.Sqlite.Integrity.Tree (BTree TableTree TablePage)

/-! ## Traversals -/

mutual
theorem nodesOf_eq : ∀ tree : BTree, nodesOf tree = tree.nodes
  | .leaf number contents => by simp [nodesOf, BTree.nodes]
  | .node number interior children => by
    simp [nodesOf, BTree.nodes, nodesOfAll_eq children]
theorem nodesOfAll_eq : ∀ trees : List BTree, nodesOfAll trees = (trees.map BTree.nodes).flatten
  | [] => rfl
  | tree :: trees => by simp [nodesOfAll, nodesOf_eq tree, nodesOfAll_eq trees]
end

theorem pagesOf_eq (tree : BTree) : pagesOf tree = tree.pages := by
  simp [pagesOf, BTree.pages, nodesOf_eq]

mutual
theorem rowsOf_eq : ∀ tree : BTree, rowsOf tree = tree.rows
  | .leaf number contents => by simp [rowsOf, BTree.rows]
  | .node number interior children => by
    simp [rowsOf, BTree.rows, rowsOfAll_eq children]
theorem rowsOfAll_eq : ∀ trees : List BTree, rowsOfAll trees = (trees.map BTree.rows).flatten
  | [] => rfl
  | tree :: trees => by simp [rowsOfAll, rowsOf_eq tree, rowsOfAll_eq trees]
end

mutual
theorem entriesOf_eq : ∀ tree : BTree, entriesOf tree = tree.entries
  | .leaf number contents => by simp [entriesOf, BTree.entries]
  | .node number interior children => by
    simp [entriesOf, BTree.entries, entriesOfAll_eq children]
theorem entriesOfAll_eq : ∀ trees : List BTree, entriesOfAll trees = trees.map BTree.entries
  | [] => rfl
  | tree :: trees => by simp [entriesOfAll, entriesOf_eq tree, entriesOfAll_eq trees]
end

theorem orderedOk_iff (tree : BTree) : orderedOk tree = true ↔ tree.Ordered := by
  unfold orderedOk
  rw [adjacentOk_iff, entriesOf_eq]
  simp [BTree.Ordered]

theorem treeClaim_pages (tree : BTree) : tree.number :: (pagesOf tree).tail = tree.pages := by
  rw [pagesOf_eq]
  cases tree <;> simp [BTree.pages, BTree.nodes, BTree.number]

/-! ## `certify` is sound -/

theorem pageAtOk_sound {file : Bytes} {header : Header} {number : Nat} {page : TablePage}
    (h : pageAtOk file header number page = true) : Integrity.Tree.PageAt file header number page := by
  cases page with
  | leaf contents =>
    simp only [pageAtOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨kind, h⟩ := h
    split at h
    next view hview => exact ⟨kind, view, hview, by simpa using h⟩
    next => cases h
  | interior node =>
    simp only [pageAtOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨kind, h⟩ := h
    split at h
    next view hview => exact ⟨kind, view, hview, by simpa using h⟩
    next => cases h

/-- The nodes of a child are nodes of its parent. -/
theorem nodes_child {number : Nat} {node : Integrity.Interior.Node} {children : List BTree}
    {child : BTree} (hc : child ∈ children) {entry : Nat × TablePage}
    (he : entry ∈ child.nodes) : entry ∈ (BTree.node number node children).nodes := by
  simp only [BTree.nodes, List.mem_cons, List.mem_flatten, List.mem_map]
  exact .inr ⟨child.nodes, ⟨child, hc, rfl⟩, he⟩

theorem at_of_links {file : Bytes} {header : Header} :
    ∀ (fuel : Nat) (tree : BTree), linksOk fuel tree = true →
      (∀ entry ∈ tree.nodes, Integrity.Tree.PageAt file header entry.1 entry.2) → tree.At file header
  | 0, _, h, _ => by simp [linksOk] at h
  | _ + 1, .leaf number contents, _, pages => .leaf (pages (number, .leaf contents) (by simp [BTree.nodes]))
  | fuel + 1, .node number node children, h, pages => by
    simp only [linksOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨numbers, all⟩ := h
    refine .node (pages (number, .interior node) (by simp [BTree.nodes])) numbers fun child hc =>
      at_of_links fuel child (all child hc) fun entry he => pages entry (nodes_child hc he)

theorem uniformOk_sound : ∀ (height : Nat) (tree : BTree), uniformOk height tree = true →
    tree.Uniform height
  | 0, .leaf .., _ => .leaf
  | 0, .node .., h => by simp [uniformOk] at h
  | _ + 1, .leaf .., h => by simp [uniformOk] at h
  | height + 1, .node _ _ children, h => by
    simp only [uniformOk, List.all_eq_true] at h
    exact .node fun child hc => uniformOk_sound height child (h child hc)

theorem tableTree_of_shapeOk {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : shapeOk file header root tree = true)
    (pages : ∀ entry ∈ nodesOf tree, pageAtOk file header entry.1 entry.2 = true) :
    TableTree file header root tree := by
  unfold shapeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨scope, root⟩, links⟩, uniform⟩, rest⟩, ordered⟩ := h
  obtain ⟨height, hlt, uniform⟩ := List.any_eq_true.mp uniform
  obtain ⟨nodup, range, valid⟩ := of_decide_eq_true rest
  rw [pagesOf_eq] at nodup range
  rw [nodesOf_eq] at valid pages
  exact ⟨of_decide_eq_true scope, beq_iff_eq.mp root,
    at_of_links _ _ links fun entry he => pageAtOk_sound (pages entry he),
    ⟨height, uniformOk_sound _ _ uniform, Nat.succ_le_of_lt (List.mem_range.mp hlt)⟩, nodup, range, valid,
    (orderedOk_iff tree).mp ordered⟩

theorem extracted_of_certifyShape {interp : Integrity.Interpretation} {file : Bytes}
    {e : Extraction} (h : certifyShape interp file e = true)
    (pages : ∀ tree ∈ e.trees, ∀ entry ∈ nodesOf tree,
      pageAtOk file e.header entry.1 entry.2 = true) : Extracted interp file e := by
  unfold certifyShape at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨gates, frame⟩, admitted⟩, freelist⟩, schema⟩, schemaDecoded⟩,
    schemaSupported⟩, tablesOnly⟩, coherent⟩, length⟩, trees⟩, free⟩, decoded⟩, records⟩,
    affinity⟩ := h
  have schemaDecoded := of_decide_eq_true schemaDecoded
  have schemaSupported := of_decide_eq_true schemaSupported
  have free := of_decide_eq_true free
  have decoded := of_decide_eq_true decoded
  have records := of_decide_eq_true records
  have affinity := of_decide_eq_true affinity
  simp only [rowsOf_eq, nodesOf_eq] at schemaDecoded schemaSupported free decoded records affinity
  have a1 : Gates e.header := of_decide_eq_true gates
  have a2 : frame? file = some e.frame := of_decide_eq_true frame
  have a3 : FrameAdmitted e.header e.frame := of_decide_eq_true admitted
  have a3' : freelist? file = some e.freelist := of_decide_eq_true freelist
  have a4 : TableTree file e.header 1 e.schema :=
    tableTree_of_shapeOk schema (pages _ List.mem_cons_self)
  have a5 : indexesOf (e.objects interp) = [] := List.isEmpty_iff.mp tablesOnly
  have a6 := of_decide_eq_true coherent
  have a7 : List.Forall₂ (fun table tree => TableTree file e.header table.1.row.rootPage tree)
      (tablesOf (e.objects interp)) e.tables := by
    refine List.forall₂_iff_zip.mpr ⟨Nat.eq_of_beq_eq_true length, fun {table tree} hab => ?_⟩
    have shape := List.all_eq_true.mp trees (table, tree) hab
    simp only at shape
    exact tableTree_of_shapeOk shape (pages tree (List.mem_cons_of_mem _ (List.of_mem_zip hab).2))
  exact ⟨a1, a2, a3, a3', a4, schemaDecoded, schemaSupported, a5, a6, a7, free, decoded, records,
    affinity⟩

theorem extracted_of_certify {interp : Integrity.Interpretation} {file : Bytes} {e : Extraction}
    (h : certify interp file e = true) : Extracted interp file e := by
  simp only [certify, Bool.and_eq_true, List.all_eq_true, pagesOk] at h
  exact extracted_of_certifyShape h.1 fun tree ht entry he => h.2 tree ht entry he

end Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated
