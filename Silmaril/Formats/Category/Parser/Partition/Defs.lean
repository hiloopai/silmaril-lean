module

public import Silmaril.Formats.Category.Parser.Defs
public import Silmaril.Prelude.Bytes.Tagged.Defs

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory

/-- A deterministic parser with a byte-exact tagged decomposition of each successful parse. -/
structure PartitionedParser (Tag : Type) where
  parser : ByteUnambiguousRelationCat
  tree : (bytes : Bytes) → parser.obj.ast → TBytes Tag bytes.length
  exact : ∀ {bytes ast}, parser.obj.rel bytes ast → (tree bytes ast).bytes = bytes.toList

namespace PartitionedParser

/-- Serialize a decomposition using its byte denotation. -/
def serialize {Tag : Type} (p : PartitionedParser Tag) (bytes : Bytes)
    (ast : p.parser.obj.ast) : Bytes :=
  Bytes.ofList (p.tree bytes ast).bytes

/-- A view of the exact tree at a successful parse. -/
def parsedTree {Tag : Type} (p : PartitionedParser Tag) {bytes : Bytes} {ast : p.parser.obj.ast}
    (h : p.parser.obj.rel bytes ast) : {t : TBytes Tag bytes.length // t.bytes = bytes.toList} :=
  ⟨p.tree bytes ast, p.exact h⟩

/-- A decomposition returned by an executable parser, with its width independent of the input. -/
structure Packed (Tag : Type) where
  width : Nat
  tree : TBytes Tag width

namespace Packed

variable {Tag : Type}

def empty : Packed Tag := ⟨0, .empty⟩

def leaf (tag : Tag) (wire : List UInt8) : Packed Tag :=
  if h : 0 < wire.length then ⟨wire.length, .leaf tag wire.length (KBytes.leVal wire) h⟩ else empty

def append (tag : Tag) (a b : Packed Tag) : Packed Tag :=
  if a.width == 0 then b else if b.width == 0 then a else ⟨_, .node tag a.tree b.tree⟩

/-- Build a balanced binary tree for a sequence, retaining the named grouping node. -/
def group (tag joinTag : Tag) (children : Array (Packed Tag)) : Packed Tag :=
  let t := combine children.size 0 children.size
  ⟨_, .node tag t.tree .empty⟩
where
  combine : Nat → Nat → Nat → Packed Tag
    | 0, _, _ => empty
    | fuel + 1, start, count =>
      if count ≤ 1 then children[start]?.getD empty
      else
        let half := count / 2
        (combine fuel start half).append joinTag (combine fuel (start + half) (count - half))

end Packed

/-- Retain the tree in the output for serialization from the AST alone. -/
def retainTree {Tag : Type} (p : PartitionedParser Tag) : ByteUnambiguousRelationCat :=
  ⟨⟨Packed Tag × p.parser.obj.ast, fun bytes (t, a) =>
      p.parser.obj.rel bytes a ∧ t = ⟨bytes.length, p.tree bytes a⟩⟩, by
    rintro bytes ⟨_, a⟩ ⟨_, b⟩ ⟨ha, rfl⟩ ⟨hb, rfl⟩
    rw [p.parser.property ha hb]⟩

/-- Executable parser adapter. The result carries the tree independently of the input;
the guard checks the width and full byte denotation before accepting it. -/
def checked {Tag A : Type} (decode : Bytes → Option (Packed Tag × A))
    (input : Bytes) : Option (Packed Tag × A) := do
  let result ← decode input
  if result.1.width = input.length ∧ result.1.tree.bytes = input.toList then some result else none

def checkedTree {Tag A : Type} (input : Bytes) (result : Packed Tag × A) (fallback : Tag) :
    TBytes Tag input.length :=
  if h : result.1.width = input.length then h ▸ result.1.tree
  else if w : 0 < input.length then .leaf fallback input.length (KBytes.leVal input.toList) w
  else (Nat.eq_zero_of_not_pos w).symm ▸ .empty

end PartitionedParser

namespace DecoderParser

/-- Pull a decoder back along a partial byte slice. Both the function and its graph
retain the successful target parse, including when several slice arrows are composed. -/
def onSlice (target : DecoderParser) (slice : Bytes → Option target.Input) : DecoderParser :=
  ⟨Bytes, target.Output, fun bytes => (slice bytes).bind target.parse⟩

def toSlice (target : DecoderParser) (slice : Bytes → Option target.Input) :
    onSlice target slice ⟶ target := ⟨slice, id, fun h => h⟩

end DecoderParser

/-- Replace the middle tree in a fixed binary context. Its type index forces the
replacement to have the same width as the original region. -/
def refinePartition {Tag : Type} {l n r : Nat} (tag : Tag)
    (left : TBytes Tag l) (child : TBytes Tag n) (right : TBytes Tag r) :
    TBytes Tag (l + n + r) :=
  .node tag (.node tag left child) right

end Silmaril.Formats
