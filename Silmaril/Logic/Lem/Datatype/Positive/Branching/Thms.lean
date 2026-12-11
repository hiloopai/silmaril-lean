module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Fold
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Fold

/-! # Induction and unique folds on the declared types -/

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
open Core
variable {H : Header} {G : Group H} {L : Labels G} {D : TypeModel} {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (h : L.Realizes D)

/-- A function argument supplies a hypothesis at every input, including
when its range contains products, lists, or further function fields. -/
theorem inductionOn (P : (i : H.Index) → Val δ (H.self ν i) → Prop)
    (step : ∀ i c xs, (∀ j, Code.All P (L.slot i c j) (xs j)) → P i (h.make ν δ i c xs))
    (i : H.Index) (x : Val δ (H.self ν i)) : P i x :=
  Proofs.inductionOn h P step i x

variable {R : H.Index → Type} (b : L.Algebra (H.values D ν δ) R)

theorem fold_eq (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (L.args ν i c)) :
    h.fold b i (h.make ν δ i c xs) = b i c (fun j => Code.mapChildren (h.fold b) (L.slot i c j) (xs j)) :=
  Proofs.fold_eq h b i c xs

theorem fold_unique (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) = b i c (fun j => Code.mapChildren f (L.slot i c j) (xs j))) :
    f = h.fold b :=
  Proofs.fold_unique h b f eqn

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels.Realizes
