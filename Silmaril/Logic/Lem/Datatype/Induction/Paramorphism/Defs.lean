module

public import Silmaril.Logic.Lem.Datatype.Induction.Thms

/-! # Structural recursion with access to the original fields

A clause such as `is_binary_prim_app_value_of_expr f && is_value_of_expr x`
needs the child f itself as well as the recursive result at x.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Group
open Core
variable {H : Header} {G : Group H} {I : TypeModel} (ν : Sizes H.lengths) (δ : TyEnv H.params)
  {R : H.Index → Type}

abbrev ParaAlgebra (G : Group H) (R : H.Index → Type) :=
  (i : H.Index) → (c : G.Tag i) → Curried.Args δ (G.args ν i c) →
    ((j : G.Slot i c) → (G.field i c j).Result (H.values I ν δ) R) → R i

variable (h : G.Realizes I) (b : G.ParaAlgebra (I := I) ν δ R)

def Tree.para : {s : Field H} → G.Tree (H.values I ν δ) s → s.Result (H.values I ν δ) R
  | _, .atom _ x => x
  | _, .node i c xs => b i c (fun j => h.fieldEquiv ν δ _ (xs j)) (fun j => (xs j).para)
  | _, .pair x y => (x.para, y.para)
  | _, .many _ xs => List.ofFn fun j => (xs j).para

def Realizes.para (i : H.Index) (x : Val δ (H.self ν i)) : R i :=
  ((h.fieldEquiv ν δ (.member i)).symm x).para ν δ h b

end Silmaril.Logic.Lem.Datatype.Group
