module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
public import Silmaril.Logic.Lem.Library.Word.Bodies.PaddingLaws
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Boundary.Pad
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Boundary.Both

/-! # The three sign-padding rows and the guarded polymorphic function -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
open Core Library

/-- The inferred export in the fixed scalar catalogue, at every
assignment of its element type. -/
theorem padded (isa : Bool) (δ : TyEnv 1) (n : Nat) (s : (δ 0).carrier) (xs : List (δ 0).carrier) :
    pad isa δ n s xs = xs.take n ++ List.replicate (n - xs.length) s :=
  Proofs.padded isa δ n s xs

theorem pad_fixed {base} (s : Word.Representation.Shapes (Scalar.types base)) (isa : Bool) :
    let f := pad isa (fun _ => ⟨Bool, false⟩)
    Word.Bodies.padStep s (target isa) f = f := by
  apply (Word.Bodies.pad_iff s _ _).mpr
  funext n b xs
  exact padded isa (fun _ => ⟨Bool, false⟩) n b xs

/-- The Standard export uses the supplied operator in source order.
There is no commutativity or equal-length assumption. -/
theorem padded_zip (isa : Bool) (op : Bool → Bool → Bool) (x y : Bool) (xs ys : List Bool) :
    both isa op x xs y ys = List.zipWith op (xs ++ List.replicate (ys.length - xs.length) x)
      (ys ++ List.replicate (xs.length - ys.length) y) :=
  Proofs.padded_zip isa op x y xs ys

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
