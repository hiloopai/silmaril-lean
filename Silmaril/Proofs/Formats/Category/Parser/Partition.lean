module

public import Silmaril.Formats.Category.Parser.Partition.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Category.Parser.Partition
open Silmaril Silmaril.Formats CategoryTheory

theorem checked_guard {Tag A : Type} (decode : Bytes → Option (PartitionedParser.Packed Tag × A))
    {bytes : Bytes} {ast : PartitionedParser.Packed Tag × A}
    (h : PartitionedParser.checked decode bytes = some ast) :
    ast.1.width = bytes.length ∧ ast.1.tree.bytes = bytes.toList := by
  unfold PartitionedParser.checked at h
  obtain ⟨result, _, hr⟩ := Option.bind_eq_some_iff.mp h
  change (if result.1.width = bytes.length ∧ result.1.tree.bytes = bytes.toList
    then some result else none) = some ast at hr
  split at hr
  · cases Option.some.inj hr
    assumption
  · contradiction

theorem checked_exact {Tag A : Type} (decode : Bytes → Option (PartitionedParser.Packed Tag × A))
    (fallback : Tag) {bytes : Bytes} {ast : PartitionedParser.Packed Tag × A}
    (h : PartitionedParser.checked decode bytes = some ast) :
    (PartitionedParser.checkedTree bytes ast fallback).bytes = bytes.toList := by
  have ok := checked_guard decode h
  unfold PartitionedParser.checkedTree
  rw [dite_eq_left ok.1]
  have castBytes {m n : Nat} (e : m = n) (t : TBytes Tag m) :
      (e ▸ t : TBytes Tag n).bytes = t.bytes := by cases e; rfl
  exact (castBytes ok.1 _).trans ok.2

theorem checked_serialize {Tag A : Type} (decode : Bytes → Option (PartitionedParser.Packed Tag × A))
    {bytes : Bytes} {ast : PartitionedParser.Packed Tag × A}
    (h : PartitionedParser.checked decode bytes = some ast) :
    Bytes.ofList ast.1.tree.bytes = bytes := by
  rw [(checked_guard decode h).2, Bytes.ofList_toList]

theorem composed_refinement {Tag : Type} {X Y Z : DecoderParser}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : PartitionedParser Tag)
    (input : X.Input) (ast : X.Output) (parsed : X.parse input = some ast)
    (bytes : Bytes) (targetInput : Z.Input → Bytes) (targetAst : Z.Output → p.parser.obj.ast)
    (read : ∀ {x a}, Z.parse x = some a → p.parser.obj.rel (targetInput x) (targetAst a))
    (slice : ∀ {x}, (f ≫ g).transport input = some x → targetInput x = bytes)
    {l r : Nat} (tag : Tag) (left : TBytes Tag l) (old : TBytes Tag bytes.length)
    (right : TBytes Tag r) (wire : old.bytes = bytes.toList) :
    ∃ x, ∃ e : targetInput x = bytes, (f ≫ g).transport input = some x ∧
      (refinePartition tag left (e ▸ p.tree (targetInput x) (targetAst ((f ≫ g).project ast)))
        right).bytes = (refinePartition tag left old right).bytes := by
  obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ((f ≫ g).preserves parsed)
  have e := slice hx
  have hb := p.exact (read ha)
  refine ⟨x, e, hx, ?_⟩
  cases e
  simp only [refinePartition, TBytes.bytes, hb, wire]

end Silmaril.Proofs.Formats.Category.Parser.Partition
