module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Defs

/-! # Interpreting Product_Type at a ground specialization -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open HOLLight (Carrier)
open Isabelle.HOL.Native.Product (equiv carrier)

universe u
variable {A B C : Type} {X Y Z : Carrier.{u}}
  (a : A ≃ X.val) (b : B ≃ Y.val) (c : C ≃ Z.val)

/-- The codomain is exactly the typedef range of Pair_Rep. -/
noncomputable def coordinates : A × B ≃ (carrier X Y).val :=
  (a.prodCongr b).trans (equiv X Y)

/-- Necessary and sufficient compatibility with the constructor. A
permutation of the product carrier alone need not preserve coordinates. -/
theorem pair_iff (p : A × B ≃ (carrier X Y).val) :
    a.arrowCongr (b.arrowCongr p) Prod.mk = (fun x y => equiv X Y (x, y)) ↔
      p = coordinates a b := by
  refine ⟨fun h => Equiv.ext fun ⟨x, y⟩ => ?_, fun h => ?_⟩
  · simpa [coordinates, Equiv.arrowCongr] using congrFun (congrFun h (a x)) (b y)
  · subst p; funext x y; simp [coordinates, Equiv.arrowCongr]

theorem fst_eq :
    (coordinates a b).arrowCongr a Prod.fst = (fun p => ((equiv X Y).symm p).1) := by
  funext p; exact a.apply_symm_apply _

theorem snd_eq :
    (coordinates a b).arrowCongr b Prod.snd = (fun p => ((equiv X Y).symm p).2) := by
  funext p; exact b.apply_symm_apply _

/-- Product_Type.curry_def at the entire higher-order type. -/
theorem curry_eq :
    ((coordinates a b).arrowCongr c).arrowCongr (a.arrowCongr (b.arrowCongr c)) Function.curry =
      (fun f x y => f (equiv X Y (x, y))) := by
  funext f x y; simp [coordinates, Equiv.arrowCongr, Function.curry]

/-- Product_Type.case_prod_unfold including partial application. -/
theorem uncurry_eq :
    (a.arrowCongr (b.arrowCongr c)).arrowCongr ((coordinates a b).arrowCongr c) Function.uncurry =
      (fun f p => f ((equiv X Y).symm p).1 ((equiv X Y).symm p).2) := by
  funext f p; simp [coordinates, Equiv.arrowCongr, Function.uncurry]

end Silmaril.Logic.Lem.ToIsabelle.Tuple
