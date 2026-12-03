module

import Silmaril.Prelude.PackedTree.Thms

@[expose] public section

namespace Silmaril.PackedTree

private def left : Segment :=
  { start := 0, bytes := KBytes.leaf 2 0x4241, positive := by decide, wellFormed := by decide }

private def right : Segment :=
  { start := 5, bytes := KBytes.leaf 1 0x43, positive := by decide, wellFormed := by decide }

private def zero : Segment :=
  { start := 8, bytes := KBytes.leaf 1 0, positive := by decide, wellFormed := by decide }

private def tree : Tree :=
  Tree.node (Tree.singleton left) (Tree.singleton right) 2 5 (by decide)
    (by
      intro segment hsegment
      have hsegment' : segment = left := by
        simpa [Tree.singleton, Tree.segments, Shape.segments] using hsegment
      subst segment
      decide)
    (by
      intro segment hsegment
      have hsegment' : segment = right := by
        simpa [Tree.singleton, Tree.segments, Shape.segments] using hsegment
      subst segment
      decide)

example : tree.lookup 3 = none := by decide

example : tree.contains? 1 = true := by decide

example : tree.read? 1 = some 0x42 := by decide

example : tree.contains? 3 = false := by decide

example : ∃ offset, tree.lookup 1 = some (left, offset) ∧ offset = 1 := by
  refine ⟨1, ?_, by decide⟩
  rfl

example : Tree.join? (Tree.singleton left) (Tree.singleton right) 2 5 = some tree := by
  rfl

example : Tree.join? (Tree.singleton left) (Tree.singleton right) 2 1 = none := by decide

example : (Tree.singleton zero).read? 8 = some 0 := by decide

end Silmaril.PackedTree
