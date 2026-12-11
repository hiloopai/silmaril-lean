module

public import Silmaril.Formats.Category.Parser.Partition.Defs
import Silmaril.Proofs.Formats.Category.Parser.Partition

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory

namespace PartitionedParser

/-- Every successful parse round-trips by serializing its tree. -/
theorem lossless {Tag : Type} (p : PartitionedParser Tag) {bytes : Bytes} {ast : p.parser.obj.ast}
    (h : p.parser.obj.rel bytes ast) : p.serialize bytes ast = bytes := by
  rw [serialize, p.exact h, Bytes.ofList_toList]

/-- Any partitioned parser becomes lossless on ASTs that retain its tree. -/
theorem retained_lossless {Tag : Type} (p : PartitionedParser Tag) {bytes : Bytes}
    {ast : Packed Tag × p.parser.obj.ast} (h : p.retainTree.obj.rel bytes ast) :
    Bytes.ofList ast.1.tree.bytes = bytes := by
  obtain ⟨parsed, ht⟩ := h
  rw [ht]
  exact p.lossless parsed

theorem checked_width {Tag A : Type} (decode : Bytes → Option (Packed Tag × A))
    {bytes : Bytes} {ast : Packed Tag × A} (h : checked decode bytes = some ast) :
    ast.1.width = bytes.length :=
  (Proofs.Formats.Category.Parser.Partition.checked_guard decode h).1

theorem checked_exact {Tag A : Type} (decode : Bytes → Option (Packed Tag × A))
    (fallback : Tag) {bytes : Bytes} {ast : Packed Tag × A}
    (h : checked decode bytes = some ast) : (checkedTree bytes ast fallback).bytes = bytes.toList :=
  Proofs.Formats.Category.Parser.Partition.checked_exact decode fallback h

/-- A checked executable decoder is a partitioned parser. -/
def ofDecoder {Tag A : Type} (decode : Bytes → Option (Packed Tag × A)) (fallback : Tag) :
    PartitionedParser Tag :=
  ⟨⟨⟨_, EncRel.ofDecoder (checked decode)⟩, EncRel.ofDecoder_functional _⟩,
    fun b a => checkedTree b a fallback, checked_exact decode fallback⟩

/-- The checked decoder's AST carries its own byte-exact serializer. -/
theorem ofDecoder_lossless {Tag A : Type} (decode : Bytes → Option (Packed Tag × A))
    (fallback : Tag) {bytes : Bytes} {ast : Packed Tag × A}
    (h : (ofDecoder decode fallback).parser.obj.rel bytes ast) :
    Bytes.ofList ast.1.tree.bytes = bytes := by
  exact Proofs.Formats.Category.Parser.Partition.checked_serialize decode h

end PartitionedParser

/-- Composing two success-preserving decoder arrows determines a parsed slice.
Replacing that slice in its enclosing context leaves the enclosing bytes intact
when the old subtree denotes the transported slice. -/
theorem refinePartition_comp {Tag : Type} {X Y Z : DecoderParser}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : PartitionedParser Tag)
    (input : X.Input) (ast : X.Output) (parsed : X.parse input = some ast)
    (bytes : Bytes) (targetInput : Z.Input → Bytes) (targetAst : Z.Output → p.parser.obj.ast)
    (read : ∀ {x a}, Z.parse x = some a → p.parser.obj.rel (targetInput x) (targetAst a))
    (slice : ∀ {x}, (f ≫ g).transport input = some x → targetInput x = bytes)
    {l r : Nat} (tag : Tag) (left : TBytes Tag l) (old : TBytes Tag bytes.length)
    (right : TBytes Tag r) (wire : old.bytes = bytes.toList) :
    ∃ x, ∃ e : targetInput x = bytes, (f ≫ g).transport input = some x ∧
      (refinePartition tag left (e ▸ p.tree (targetInput x) (targetAst ((f ≫ g).project ast)))
        right).bytes = (refinePartition tag left old right).bytes :=
  Proofs.Formats.Category.Parser.Partition.composed_refinement f g p input ast parsed bytes
    targetInput targetAst read slice tag left old right wire

end Silmaril.Formats
