module

public import Silmaril.Logic.Lem.Datatype.Induction.Paramorphism.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Paramorphism

/-! # Equations of simultaneous structural recursion -/

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Realizes
open Core
variable {H : Header} {G : Group H} {I : TypeModel} (h : G.Realizes I) (ν : Sizes H.lengths) (δ : TyEnv H.params)
  {R : H.Index → Type}

theorem para_make (b : G.ParaAlgebra (I := I) ν δ R) (i : H.Index) (c : G.Tag i)
    (xs : Curried.Args δ (G.args ν i c)) :
    h.para ν δ b i (h.make ν δ i c xs) =
      b i c xs (fun j => Field.mapChildren ν δ (h.para ν δ b) (G.field i c j) (xs j)) :=
  Proofs.para_make ν δ h b i c xs

theorem para_unique (b : G.ParaAlgebra (I := I) ν δ R)
    (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) =
      b i c xs (fun j => Field.mapChildren ν δ f (G.field i c j) (xs j))) :
    f = h.para ν δ b :=
  Proofs.para_unique ν δ h b f eqn

theorem para_eq_fold (b : G.Algebra (H.values I ν δ) R) :
    h.para ν δ (fun i c _ => b i c) = h.fold ν δ b :=
  h.fold_unique ν δ b _ (h.para_make ν δ _)

end Silmaril.Logic.Lem.Datatype.Group.Realizes
