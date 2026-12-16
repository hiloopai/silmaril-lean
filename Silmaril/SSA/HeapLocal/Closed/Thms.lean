module

public import Silmaril.SSA.HeapLocal.Diagrams.Thms

/-! # Symmetric monoidal closed categories of local heap algebras -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable (A H b)

/-- The separating tensor of algebras. Its unit is free at the empty footprint. -/
@[instance_reducible] noncomputable def monoidal : MonoidalCategory (Alg A H b) where
  tensorObj := tensorAlg
  tensorHom := both
  whiskerLeft X {_ _} f := both (𝟙 X) f
  whiskerRight f Y := both f (𝟙 Y)
  tensorUnit := one A H b
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit
  tensorHom_def := factor
  whiskerLeft_id := both_id
  id_whiskerRight := both_id
  id_tensorHom_id := both_id
  tensorHom_comp_tensorHom := both_comp
  associator_naturality := associate_natural
  leftUnitor_naturality := left_natural
  rightUnitor_naturality := right_natural
  pentagon := pentagon
  triangle := triangle

/-- The symmetry acts by swapping the two separating generators. -/
@[instance_reducible] noncomputable def symmetric :
    @SymmetricCategory (Alg A H b) _ (monoidal A H b) := by
  letI := monoidal A H b
  exact {
    braiding := braid
    braiding_naturality_right X {_ _} f := exchange_natural (𝟙 X) f
    braiding_naturality_left f Y := exchange_natural f (𝟙 Y)
    hexagon_forward := hexagon_forward
    hexagon_reverse := hexagon_reverse
    symmetry := exchange_twice }

/-- The right adjoint for Mathlib's left tensor uses the swap and the linear wand. -/
@[instance_reducible] noncomputable def closed :
    @MonoidalClosed (Alg A H b) _ (monoidal A H b) := by
  letI := monoidal A H b
  letI := symmetric A H b
  exact ⟨fun X => ⟨internalHom X, (tensorAdjunction X).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight X).symm⟩⟩

end Silmaril.SSA.HeapLocal.Algebra
