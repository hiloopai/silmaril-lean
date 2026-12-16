module

public import Silmaril.SSA.HeapLocal.Tracked.Thms
public import Silmaril.SSA.HeapLocal.Contrast.Thms

/-! # Both evaluation orders in the predicate monad -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA CategoryTheory
variable {W : Type} [SepAlg W] (X Y : Object W)

def opposite : Tracked (pairObj (T₁ X) Y) (T₁ (pairObj X Y)) :=
  flip (T₁ X) Y ≫ strength Y X ≫ (strongMonad W).map (flip Y X)

def leftOrder : Tracked (pairObj (T₁ X) (T₁ Y)) (T₁ (pairObj X Y)) :=
  CategoryStruct.comp (obj := Object W) (opposite X (T₁ Y)) (extend₁ (strength X Y))

def rightOrder : Tracked (pairObj (T₁ X) (T₁ Y)) (T₁ (pairObj X Y)) :=
  CategoryStruct.comp (obj := Object W) (strength (T₁ X) Y) (extend₁ (opposite X Y))

variable (A : Type) [DecidableEq A]

@[implicit_reducible] def probeObj : Object (Heap A) := ⟨Bool, fun _ => {Heap.empty}⟩

@[implicit_reducible] def allocObj : Object (Heap A) := ⟨A, fun l => {Heap.single l (.num 0)}⟩

end Silmaril.SSA.HeapLocal.Predicate
