module

public import Silmaril.Prelude.PackedNat.Bytes.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Dependent tagged segments

`Layout` records shape, lengths, annotations, and leaf tags. `Segment` fills a layout with a
genuinely length-indexed leaf family. The leaf family supplies both its byte codec and bounded
lookup, so the generic tree never flattens a segment for an indexed query.
-/

@[expose] public section

namespace Silmaril.TaggedSegments

universe u

structure LeafFamily where
  Leaf : Nat → Type u
  bytes : {n : Nat} → Leaf n → List UInt8
  get : {n : Nat} → (x : Leaf n) → Fin n → UInt8
  length_bytes : {n : Nat} → (x : Leaf n) → (bytes x).length = n
  get_eq_bytes : {n : Nat} → (x : Leaf n) → (i : Fin n) →
    get x i = (bytes x)[i.1]'(by rw [length_bytes x]; exact i.2)

inductive Layout (Ann : Type u) (Tag : Type u) : Nat → Type (u + 1) where
  | empty : Layout Ann Tag 0
  | leaf (annotation : Option Ann) (tag : Option Tag) (size : Nat) : Layout Ann Tag size
  | node (annotation : Option Ann) {m n : Nat} :
      Layout Ann Tag m → Layout Ann Tag n → Layout Ann Tag (m + n)

namespace Layout

variable {Ann Tag : Type u}

def size : {n : Nat} → Layout Ann Tag n → Nat
  | _, .empty => 0
  | _, .leaf _ _ n => n
  | _, .node _ left right => left.size + right.size

theorem size_eq_index : {n : Nat} → (layout : Layout Ann Tag n) → layout.size = n
  | _, .empty => rfl
  | _, .leaf _ _ _ => rfl
  | _, .node _ left right => by simp [size, size_eq_index left, size_eq_index right]

end Layout

def Payload (F : LeafFamily) (Ann Tag : Type u) : {n : Nat} →
    (layout : Layout Ann Tag n) →
    Type u
  | _, .empty => PUnit
  | _, .leaf _ _ n => LeafFamily.Leaf F n
  | _, .node _ left right => Payload F Ann Tag left × Payload F Ann Tag right

structure Segment (F : LeafFamily) (Ann : Type u) (Tag : Type u) (n : Nat) where
  layout : Layout Ann Tag n
  payload : Payload F Ann Tag layout

namespace Segment

variable {F G : LeafFamily} {Ann Tag : Type u} {n m k : Nat}

def bytesPayload : {n : Nat} → (layout : Layout Ann Tag n) → Payload F Ann Tag layout → List UInt8
  | _, .empty, _ => []
  | _, .leaf _ _ _, payload => LeafFamily.bytes F payload
  | _, .node _ left right, payload =>
      bytesPayload left payload.1 ++ bytesPayload right payload.2

def bytes (segment : Segment F Ann Tag n) : List UInt8 :=
  bytesPayload segment.layout segment.payload

theorem bytesPayload_length : {n : Nat} → (layout : Layout Ann Tag n) →
    (payload : Payload F Ann Tag layout) → (bytesPayload layout payload).length = n
  | _, .empty, _ => rfl
  | _, .leaf _ _ _, payload => LeafFamily.length_bytes F payload
  | _, .node _ left right, payload => by
      simp only [bytesPayload, List.length_append]
      rw [bytesPayload_length left payload.1, bytesPayload_length right payload.2]

theorem bytes_length (segment : Segment F Ann Tag n) : segment.bytes.length = n :=
  bytesPayload_length segment.layout segment.payload

def getPayload : {n : Nat} → (layout : Layout Ann Tag n) → Payload F Ann Tag layout → Fin n → UInt8
  | _, .empty, _, index => nomatch index
  | _, .leaf _ _ _, payload, index => LeafFamily.get F payload index
  | _, .node _ (m := m) (n := k) left right, payload, index =>
      if h : index.1 < left.size then
        getPayload left payload.1 ⟨index.1, by simpa [Layout.size_eq_index left] using h⟩
      else
        getPayload right payload.2 ⟨index.1 - left.size, by
          have hle : left.size ≤ index.1 := Nat.le_of_not_gt h
          have hi : index.1 < m + k := index.2
          have hl : left.size = m := Layout.size_eq_index left
          have hr : right.size = k := Layout.size_eq_index right
          omega⟩

def get (segment : Segment F Ann Tag n) (index : Fin n) : UInt8 :=
  getPayload segment.layout segment.payload index

/-- A dependent catamorphism over a layout and its payload. The leaf callback receives the
size, annotation, tag, and exact payload. -/
def foldPayload {β : Type u}
    (leaf : {n : Nat} → Option Ann → Option Tag → LeafFamily.Leaf F n → β)
    (empty : β) (node : Option Ann → β → β → β) :
    {n : Nat} → (layout : Layout Ann Tag n) → Payload F Ann Tag layout → β
  | _, .empty, _ => empty
  | _, .leaf annotation tag _, payload => leaf annotation tag payload
  | _, .node annotation left right, payload =>
      node annotation (foldPayload leaf empty node left payload.1)
        (foldPayload leaf empty node right payload.2)

/-- One projected leaf, with its relative byte offset and dependent payload. -/
structure LeafProjection (F : LeafFamily) (Ann : Type u) (Tag : Type u) where
  offset : Nat
  annotation : Option Ann
  tag : Option Tag
  size : Nat
  payload : LeafFamily.Leaf F size

def projectLeavesPayload : {n : Nat} → (layout : Layout Ann Tag n) →
    Payload F Ann Tag layout → (start : Nat) → List (LeafProjection F Ann Tag)
  | _, .empty, _, _ => []
  | _, .leaf annotation tag size, payload, start =>
      [{ offset := start, annotation := annotation, tag := tag, size := size, payload := payload }]
  | _, .node _ left right, payload, start =>
      projectLeavesPayload left payload.1 start ++
        projectLeavesPayload right payload.2 (start + left.size)

def projectLeaves (segment : Segment F Ann Tag n) : List (LeafProjection F Ann Tag) :=
  projectLeavesPayload segment.layout segment.payload 0

structure LeafIso (F G : LeafFamily) where
  equiv : (n : Nat) → LeafFamily.Leaf F n ≃ LeafFamily.Leaf G n
  bytes_eq : {n : Nat} → (x : LeafFamily.Leaf F n) → LeafFamily.bytes G ((equiv n) x) = LeafFamily.bytes F x

def mapPayload (iso : LeafIso F G) : {n : Nat} → (layout : Layout Ann Tag n) →
    Payload F Ann Tag layout → Payload G Ann Tag layout
  | _, .empty, _ => PUnit.unit
  | _, .leaf _ _ size, payload => (iso.equiv size) payload
  | _, .node _ left right, payload =>
      (mapPayload iso left payload.1, mapPayload iso right payload.2)

theorem bytes_mapPayload (iso : LeafIso F G) :
    {n : Nat} → (layout : Layout Ann Tag n) → (payload : Payload F Ann Tag layout) →
      bytesPayload (F := G) layout (mapPayload iso layout payload) =
        bytesPayload (F := F) layout payload
  | _, .empty, _ => rfl
  | _, .leaf _ _ _, payload => iso.bytes_eq payload
  | _, .node _ left right, payload => by
      simp only [bytesPayload, mapPayload]
      rw [bytes_mapPayload iso left payload.1, bytes_mapPayload iso right payload.2]

def payloadEquiv (iso : LeafIso F G) : {n : Nat} →
    (layout : Layout Ann Tag n) → Payload F Ann Tag layout ≃ Payload G Ann Tag layout
  | _, .empty => Equiv.refl PUnit
  | _, .leaf _ _ size => iso.equiv size
  | _, .node _ left right =>
      { toFun := fun payload =>
          ((payloadEquiv iso left) payload.1, (payloadEquiv iso right) payload.2)
        invFun := fun payload =>
          ((payloadEquiv iso left).symm payload.1, (payloadEquiv iso right).symm payload.2)
        left_inv := by
          intro payload
          exact Prod.ext ((payloadEquiv iso left).left_inv payload.1)
            ((payloadEquiv iso right).left_inv payload.2)
        right_inv := by
          intro payload
          exact Prod.ext ((payloadEquiv iso left).right_inv payload.1)
            ((payloadEquiv iso right).right_inv payload.2) }

theorem payloadEquiv_apply (iso : LeafIso F G) :
    {n : Nat} → (layout : Layout Ann Tag n) → (payload : Payload F Ann Tag layout) →
      (payloadEquiv iso layout) payload = mapPayload iso layout payload
  | _, .empty, _ => rfl
  | _, .leaf _ _ _, _ => rfl
  | _, .node _ left right, payload => by
      exact Prod.ext (payloadEquiv_apply iso left payload.1)
        (payloadEquiv_apply iso right payload.2)

def sigmaPayloadEquiv (iso : LeafIso F G) (n : Nat) :
    (Σ layout : Layout Ann Tag n, Payload F Ann Tag layout) ≃
      (Σ layout : Layout Ann Tag n, Payload G Ann Tag layout) where
  toFun x := ⟨x.1, (payloadEquiv iso x.1) x.2⟩
  invFun x := ⟨x.1, (payloadEquiv iso x.1).symm x.2⟩
  left_inv x := by simp
  right_inv x := by simp

theorem bytes_sigmaPayloadEquiv (iso : LeafIso F G) {n : Nat}
    (x : Σ layout : Layout Ann Tag n, Payload F Ann Tag layout) :
    bytesPayload (F := G) x.1 (sigmaPayloadEquiv iso n x |>.2) =
      bytesPayload (F := F) x.1 x.2 := by
  change bytesPayload (F := G) x.1 ((payloadEquiv iso x.1) x.2) = _
  rw [payloadEquiv_apply iso x.1 x.2]
  exact bytes_mapPayload iso x.1 x.2

def fuse (annotation : Option Ann) (left : Segment F Ann Tag m) (right : Segment F Ann Tag k) :
    Segment F Ann Tag (m + k) :=
  ⟨.node annotation left.layout right.layout, (left.payload, right.payload)⟩

def rootSplitPayload : {n : Nat} → (layout : Layout Ann Tag n) → Payload F Ann Tag layout →
    Option (Σ m : Nat, Σ k : Nat, Option Ann ×
      (Segment F Ann Tag m × Segment F Ann Tag k))
  | _, .node annotation left right, payload =>
      some ⟨_, _, (annotation,
        (@Segment.mk F Ann Tag _ left payload.1,
          @Segment.mk F Ann Tag _ right payload.2))⟩
  | _, _, _ => none

def rootSplit? (segment : Segment F Ann Tag n) :=
  rootSplitPayload segment.layout segment.payload

theorem rootSplit_fuse (annotation : Option Ann) (left : Segment F Ann Tag m)
    (right : Segment F Ann Tag k) :
    rootSplit? (fuse annotation left right) =
      some ⟨m, k, (annotation, (left, right))⟩ := by
  rfl

theorem bytes_fuse (annotation : Option Ann) (left : Segment F Ann Tag m)
    (right : Segment F Ann Tag k) :
    (fuse annotation left right).bytes = left.bytes ++ right.bytes := by rfl

end Segment

end Silmaril.TaggedSegments
