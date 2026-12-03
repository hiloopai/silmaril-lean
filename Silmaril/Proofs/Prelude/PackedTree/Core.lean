module

public import Silmaril.Prelude.PackedTree.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.PackedTree

open Silmaril.PackedTree

theorem lookupList_append (left right : List Segment) (position : Nat) :
    Tree.lookupList (left ++ right) position =
      match Tree.lookupList left position with
      | some result => some result
      | none => Tree.lookupList right position := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append, Tree.lookupList]
    by_cases h : head.contains position
    · simp [h]
    · simp [h, ih]

theorem lookupList_none_of_starts_ge {segments : List Segment} {split position : Nat}
    (hpos : position < split)
    (hstarts : ∀ segment ∈ segments, split ≤ segment.start) :
    Tree.lookupList segments position = none := by
  induction segments with
  | nil => rfl
  | cons head tail ih =>
    simp only [Tree.lookupList]
    by_cases hcontains : head.contains position
    · have hstart := hstarts head (by simp)
      simp [Segment.contains, Segment.stop] at hcontains
      omega
    · simp [hcontains]
      apply ih
      intro segment hsegment
      exact hstarts segment (by simp [hsegment])

theorem lookupList_none_of_stops_le {segments : List Segment} {split position : Nat}
    (hpos : split ≤ position)
    (hstops : ∀ segment ∈ segments, segment.stop ≤ split) :
    Tree.lookupList segments position = none := by
  induction segments with
  | nil => rfl
  | cons head tail ih =>
    simp only [Tree.lookupList]
    by_cases hcontains : head.contains position
    · have hstop := hstops head (by simp)
      simp [Segment.contains] at hcontains
      omega
    · simp [hcontains]
      apply ih
      intro segment hsegment
      exact hstops segment (by simp [hsegment])

theorem lookupShape_eq_lookupList (shape : Shape) (valid : shape.Valid) (position : Nat) :
    Tree.lookupShape shape position = Tree.lookupList shape.segments position := by
  induction shape generalizing position with
  | empty => rfl
  | leaf segment => rfl
  | node left right split ihLeft ihRight =>
    have hleft := valid.1
    have hright := valid.2.1
    have hleftBound := valid.2.2.1
    have hrightBound := valid.2.2.2
    by_cases hpos : position < split
    · simp only [Tree.lookupShape, hpos, ↓reduceIte]
      rw [ihLeft hleft position]
      simp only [Shape.segments]
      rw [lookupList_append]
      have hrightNone := lookupList_none_of_starts_ge hpos hrightBound
      by_cases hleftNone : Tree.lookupList left.segments position = none
      · simp [hleftNone, hrightNone]
      · rcases Option.ne_none_iff_exists'.mp hleftNone with ⟨result, hresult⟩
        simp [hresult]
    · have hsplit : split ≤ position := Nat.le_of_not_gt hpos
      simp only [Tree.lookupShape, hpos, ↓reduceIte]
      rw [ihRight hright position]
      simp only [Shape.segments]
      rw [lookupList_append]
      simp [lookupList_none_of_stops_le hsplit hleftBound]

theorem lookup_eq_flatten (tree : Tree) (position : Nat) :
    tree.lookup position = Tree.lookupList tree.segments position := by
  exact lookupShape_eq_lookupList tree.shape tree.valid position

theorem ordered_append {left right : List Segment} (leftOrdered : Ordered left)
    (rightOrdered : Ordered right)
    (cross : ∀ l ∈ left, ∀ r ∈ right, l.stop ≤ r.start) :
    Ordered (left ++ right) := by
  induction left with
  | nil => exact rightOrdered
  | cons head tail ih =>
    simp only [Ordered, List.cons_append, List.mem_append] at *
    constructor
    · intro child hchild
      rcases hchild with hchild | hchild
      · exact leftOrdered.1 child hchild
      · exact cross head (by simp) child hchild
    · apply ih leftOrdered.2
      intro l hl r hr
      exact cross l (by simp [hl]) r hr

theorem contains_of_lookupList {segments : List Segment} {position : Nat}
    {segment : Segment} {offset : Nat}
    (h : Tree.lookupList segments position = some (segment, offset)) :
    segment.contains position ∧ offset = segment.localOffset position := by
  induction segments with
  | nil => simp [Tree.lookupList] at h
  | cons head tail ih =>
    simp only [Tree.lookupList] at h
    split at h
    · cases h
      simp_all
    · exact ih h

theorem lookup_contains (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment.contains position :=
  (contains_of_lookupList ((lookup_eq_flatten tree position).symm ▸ h)).1

theorem lookup_offset (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : offset = segment.localOffset position :=
  (contains_of_lookupList ((lookup_eq_flatten tree position).symm ▸ h)).2

theorem lookupList_mem {segments : List Segment} {position : Nat} {segment : Segment} {offset : Nat}
    (h : Tree.lookupList segments position = some (segment, offset)) : segment ∈ segments := by
  induction segments with
  | nil => simp [Tree.lookupList] at h
  | cons head tail ih =>
    simp only [Tree.lookupList] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_mem_segments (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) : segment ∈ tree.segments := by
  rw [lookup_eq_flatten tree position] at h
  exact lookupList_mem h

theorem lookupList_none_iff (segments : List Segment) (position : Nat) :
    Tree.lookupList segments position = none ↔ ∀ segment ∈ segments, ¬ segment.contains position := by
  induction segments with
  | nil => simp [Tree.lookupList]
  | cons head tail ih =>
    simp only [Tree.lookupList]
    by_cases hh : head.contains position
    · simp [hh]
    · simp [hh, ih]

theorem lookup_none_iff (tree : Tree) (position : Nat) :
    tree.lookup position = none ↔ ¬ tree.contains position := by
  rw [lookup_eq_flatten, lookupList_none_iff]
  simp [Tree.contains, Tree.footprint]

theorem get?_some_of_contains (segment : Segment) {position : Nat}
    (h : segment.contains position) :
    ∃ value, segment.bytes.get? (segment.localOffset position) = some value := by
  refine ⟨UInt8.ofNat (segment.bytes.byte (segment.localOffset position)), ?_⟩
  simp only [KBytes.get?]
  have hoff : segment.localOffset position < segment.bytes.len := by
    simp only [Segment.localOffset, Segment.contains, Segment.stop, Segment.length] at h ⊢
    omega
  simp [hoff]

theorem read?_some_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    ∃ value, tree.read? position = some value := by
  have hc := lookup_contains tree h
  have ho := lookup_offset tree h
  rcases get?_some_of_contains segment hc with ⟨value, hv⟩
  refine ⟨value, ?_⟩
  simp [Tree.read?, h, ho, hv]

theorem read?_eq_of_lookup (tree : Tree) {position : Nat} {segment : Segment} {offset : Nat}
    (h : tree.lookup position = some (segment, offset)) :
    tree.read? position = segment.bytes.get? offset := by
  simp [Tree.read?, h]

theorem read?_none_iff (tree : Tree) (position : Nat) :
    tree.read? position = none ↔ ¬ tree.contains position := by
  constructor
  · intro hread hcontains
    have hlookup : tree.lookup position ≠ none := by
      intro hnone
      exact ((lookup_none_iff tree position).mp hnone) hcontains
    rcases Option.ne_none_iff_exists'.mp hlookup with ⟨result, hresult⟩
    rcases read?_some_of_lookup tree hresult with ⟨value, hvalue⟩
    simp [hread] at hvalue
  · intro hcontains
    have hlookup : tree.lookup position = none :=
      (lookup_none_iff tree position).mpr hcontains
    simp [Tree.read?, hlookup]

theorem contains?_eq_true_iff (tree : Tree) (position : Nat) :
    tree.contains? position = true ↔ tree.contains position := by
  simp [Tree.contains?]

theorem lookup_unique_cover_shape (shape : Shape) (valid : shape.Valid) {position : Nat}
    {chosen other : Segment} {offset : Nat}
    (hlookup : Tree.lookupShape shape position = some (chosen, offset))
    (hother : other ∈ shape.segments) (hcontains : other.contains position) :
    other = chosen := by
  induction shape generalizing position chosen offset other with
  | empty => simp [Shape.segments] at hother
  | leaf segment =>
    simp only [Tree.lookupShape] at hlookup
    split at hlookup
    · cases hlookup
      simpa [Shape.segments] using hother
    · simp at hlookup
  | node left right split ihLeft ihRight =>
    have hleftValid := valid.1
    have hrightValid := valid.2.1
    have hleftBound := valid.2.2.1
    have hrightBound := valid.2.2.2
    simp only [Shape.segments, List.mem_append] at hother
    by_cases hpos : position < split
    · simp only [Tree.lookupShape, hpos, ↓reduceIte] at hlookup
      rcases hother with hother | hother
      · exact ihLeft hleftValid hlookup hother hcontains
      · have hstart := hrightBound other hother
        simp [Segment.contains] at hcontains
        omega
    · have hsplit : split ≤ position := Nat.le_of_not_gt hpos
      simp only [Tree.lookupShape, hpos, ↓reduceIte] at hlookup
      rcases hother with hother | hother
      · have hstop := hleftBound other hother
        simp [Segment.contains] at hcontains
        omega
      · exact ihRight hrightValid hlookup hother hcontains

theorem footprint_eq_union (tree : Tree) :
    tree.footprint = {position | ∃ segment ∈ tree.segments,
      position ∈ Tree.interval segment.start segment.length} := by
  rfl

theorem flatten_map (tree : Tree) :
    tree.flatten = tree.segments.map (fun s => (s.start, s.bytes)) := rfl

theorem adjacent_allowed (left right : Segment) (h : left.stop = right.start) :
    left.stop ≤ right.start := by omega

theorem overlap_rejected (left right : Segment) (h : right.start < left.stop) :
    ¬ left.stop ≤ right.start := by omega

end Silmaril.Proofs.Prelude.PackedTree
