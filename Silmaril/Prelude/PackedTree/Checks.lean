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

example : tree.segments.length = 2 := by rfl

example : Tree.join? (Tree.singleton left) (Tree.singleton right) 2 1 = none := by
  simp [Tree.join?]

example : (Tree.singleton zero).read? 8 = some 0 := by decide

end Silmaril.PackedTree
