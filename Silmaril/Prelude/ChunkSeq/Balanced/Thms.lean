module

public import Silmaril.Prelude.ChunkSeq.Balanced.Defs
import Silmaril.Proofs.Prelude.ChunkSeq.Balanced
import Init.Data.List.Lemmas

@[expose] public section
namespace Silmaril.ChunkSeq.Balanced

universe u
variable {α : Type u} {side : Side} {width : Nat}

open Silmaril.Proofs.ChunkSeq.Balanced

theorem Side.orient_orient (side : Side) (items : List α) : side.orient (side.orient items) = items :=
  Silmaril.Proofs.ChunkSeq.Balanced.orient_orient side items

theorem Side.orient_snoc (side : Side) (items : List α) (item : α) :
    side.orient (items ++ [item]) =
      match side with | .left => side.orient items ++ [item] | .right => item :: side.orient items := by
  cases side <;> simp [Side.orient]

namespace Tree

theorem toList_ofList (items : List α) : (ofList items).toList = items := tree_list_ofList items

theorem toList_push (tree : Tree α) (item : α) : (tree.push item).toList = tree.toList ++ [item] :=
  tree_list_push tree item

theorem ofList_append (items : List α) (item : α) : ofList (items ++ [item]) = (ofList items).push item :=
  tree_ofList_append items item

theorem toListOn_ofListOn (side : Side) (items : List α) :
    (ofListOn side items).toListOn side = items := by
  simp [toListOn, ofListOn, toList_ofList, Side.orient_orient]

theorem canonical_iff {tree : Tree α} : tree.Canonical side ↔ tree = tree.canon :=
  tree_canonical_iff

theorem canonical_ofListOn (side : Side) (items : List α) : (ofListOn side items).Canonical side := by
  rw [Canonical, toListOn_ofListOn]

theorem canonical_ofList (items : List α) : (ofList items).Canonical :=
  canonical_ofListOn .left items

theorem toList_canon (tree : Tree α) : tree.canon.toList = tree.toList := toList_ofList _

theorem canonical_canon (tree : Tree α) : tree.canon.Canonical side :=
  canonical_iff.mpr (congrArg ofList (toList_canon tree).symm)

theorem canon_idem (tree : Tree α) : tree.canon.canon = tree.canon :=
  congrArg ofList (toList_canon tree)

theorem eq_of_toListOn_eq {a b : Tree α} (ha : a.Canonical side) (hb : b.Canonical side)
    (h : a.toListOn side = b.toListOn side) : a = b :=
  ha.trans ((congrArg (ofListOn side) h).trans hb.symm)

theorem canonical_push {tree : Tree α} (h : tree.Canonical side) (item : α) :
    (tree.push item).Canonical side := by
  apply canonical_iff.mpr
  simpa only [canon, toList_push, ofList_append] using congrArg (·.push item) (canonical_iff.mp h)

theorem wellSized {tree : Tree α} (canonical : tree.Canonical side) : tree.WellSized :=
  tree_sized canonical

theorem size_eq {tree : Tree α} (canonical : tree.Canonical side) : tree.size = tree.toList.length :=
  tree_size_eq (wellSized canonical)

theorem get?_eq {tree : Tree α} (canonical : tree.Canonical side) (index : Nat) :
    tree.get? index = tree.toList[index]? := tree_get (wellSized canonical) index

theorem windowAcc_spec {tree : Tree α} (canonical : tree.Canonical side)
    (offset count : Nat) (suffix : List α) :
    tree.windowAcc offset count suffix =
      (tree.toList.drop offset).take count ++ suffix :=
  Silmaril.Proofs.ChunkSeq.Balanced.tree_window_acc (wellSized canonical) offset count suffix

end Tree

namespace Chunks

theorem toList_ofList (width : Nat) (items : List α) : (ofList width items).toList = items :=
  chunks_list_ofList width items

theorem toList_push (width : Nat) (chunks : Chunks α) (item : α) :
    (chunks.push width item).toList = chunks.toList ++ [item] := chunks_list_push width chunks item

theorem ofList_append (width : Nat) (items : List α) (item : α) :
    ofList width (items ++ [item]) = (ofList width items).push width item := chunks_ofList_append width items item

theorem toListOn_ofListOn (side : Side) (width : Nat) (items : List α) :
    (ofListOn side width items).toListOn side = items := by
  simp [toListOn, ofListOn, toList_ofList, Side.orient_orient]

theorem canonical_iff {chunks : Chunks α} : chunks.Canonical width side ↔ chunks = chunks.canon width :=
  chunks_canonical_iff

theorem canonical_ofListOn (side : Side) (width : Nat) (items : List α) :
    (ofListOn side width items).Canonical width side := by
  rw [Canonical, toListOn_ofListOn]

theorem canonical_ofList (width : Nat) (items : List α) : (ofList width items).Canonical width :=
  canonical_ofListOn .left width items

theorem toList_canon (width : Nat) (chunks : Chunks α) : (chunks.canon width).toList = chunks.toList :=
  toList_ofList _ _

theorem canonical_canon (width : Nat) (chunks : Chunks α) : (chunks.canon width).Canonical width side :=
  canonical_iff.mpr (congrArg (ofList width) (toList_canon width chunks).symm)

theorem canon_idem (width : Nat) (chunks : Chunks α) : (chunks.canon width).canon width = chunks.canon width :=
  congrArg (ofList width) (toList_canon width chunks)

theorem eq_of_toListOn_eq {a b : Chunks α} (ha : a.Canonical width side) (hb : b.Canonical width side)
    (h : a.toListOn side = b.toListOn side) : a = b :=
  ha.trans ((congrArg (ofListOn side width) h).trans hb.symm)

theorem canonical_push {chunks : Chunks α} (h : chunks.Canonical width side) (item : α) :
    (chunks.push width item).Canonical width side := by
  apply canonical_iff.mpr
  simpa only [canon, toList_push, ofList_append] using congrArg (push width · item) (canonical_iff.mp h)

theorem wellFormed {chunks : Chunks α} (canonical : chunks.Canonical width side) : chunks.WellFormed width :=
  chunks_formed canonical

theorem size_eq {chunks : Chunks α} (canonical : chunks.Canonical width side) :
    chunks.size width = chunks.toList.length := chunks_size_eq (wellFormed canonical)

theorem get?_eq {chunks : Chunks α} (canonical : chunks.Canonical width side) (index : Nat) :
    chunks.get? width index = chunks.toList[index]? := chunks_get (wellFormed canonical) index

end Chunks

namespace Seq

theorem ext {first second : Seq side α} (same : first.val = second.val) : first = second := by
  cases first; cases second; cases same; rfl

def ofList (side : Side) (items : List α) : Seq side α :=
  ⟨Tree.ofListOn side items, Tree.canonical_ofListOn side items⟩

/-- Insert at the right of a left-packed sequence, or at the left of a right-packed one. -/
def insert (seq : Seq side α) (item : α) : Seq side α :=
  ⟨seq.val.push item, Tree.canonical_push seq.property item⟩

theorem toList_ofList (items : List α) : (ofList side items).toList = items :=
  Tree.toListOn_ofListOn side items

theorem ofList_toList (seq : Seq side α) : ofList side seq.toList = seq := ext seq.property.symm

theorem eq_of_toList_eq {a b : Seq side α} (h : a.toList = b.toList) : a = b :=
  ext (Tree.eq_of_toListOn_eq a.property b.property h)

theorem toList_insert (seq : Seq side α) (item : α) : (seq.insert item).toList =
    match side with | .left => seq.toList ++ [item] | .right => item :: seq.toList := by
  cases side <;> simp [toList, insert, Tree.toListOn, Tree.toList_push, Side.orient]

theorem size_eq (seq : Seq side α) : seq.size = seq.toList.length :=
  (Tree.size_eq seq.property).trans (orient_length side seq.val.toList).symm

theorem get?_eq (seq : Seq side α) (index : Nat) : seq.get? index = seq.toList[index]? := seq_get seq index

end Seq

namespace Chunked

theorem ext {first second : Chunked side width α} (same : first.val = second.val) : first = second := by
  cases first; cases second; cases same; rfl

def ofList (side : Side) (width : Nat) (items : List α) : Chunked side width α :=
  ⟨Chunks.ofListOn side width items, Chunks.canonical_ofListOn side width items⟩

/-- Insert at the partial-chunk end, pushing a newly filled chunk into the tree if needed. -/
def insert (seq : Chunked side width α) (item : α) : Chunked side width α :=
  ⟨seq.val.push width item, Chunks.canonical_push seq.property item⟩

theorem toList_ofList (items : List α) : (ofList side width items).toList = items :=
  Chunks.toListOn_ofListOn side width items

theorem ofList_toList (seq : Chunked side width α) : ofList side width seq.toList = seq :=
  ext seq.property.symm

theorem eq_of_toList_eq {a b : Chunked side width α} (h : a.toList = b.toList) : a = b :=
  ext (Chunks.eq_of_toListOn_eq a.property b.property h)

theorem toList_insert (seq : Chunked side width α) (item : α) : (seq.insert item).toList =
    match side with | .left => seq.toList ++ [item] | .right => item :: seq.toList := by
  cases side <;> simp [toList, insert, Chunks.toListOn, Chunks.toList_push, Side.orient]

theorem size_eq (seq : Chunked side width α) : seq.size = seq.toList.length :=
  (Chunks.size_eq seq.property).trans (orient_length side seq.val.toList).symm

theorem get?_eq (seq : Chunked side width α) (index : Nat) : seq.get? index = seq.toList[index]? :=
  chunked_get seq index

end Chunked
end Silmaril.ChunkSeq.Balanced
