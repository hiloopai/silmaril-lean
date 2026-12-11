module

public import Silmaril.Logic.Lem.Datatype.Induction.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Induction

/-! # Simultaneous induction and unique structural folds on nominal carriers -/

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Realizes
open Core
variable {H : Header} {G : Group H} {I : TypeModel} (h : G.Realizes I)
  (ν : Sizes H.lengths) (δ : TyEnv H.params)

theorem inductionOn (P : (i : H.Index) → Val δ (H.self ν i) → Prop)
    (step : ∀ i c xs, (∀ j, Field.All ν δ P (G.field i c j) (xs j)) →
      P i (h.make ν δ i c xs)) (i : H.Index) (x : Val δ (H.self ν i)) : P i x :=
  Proofs.inductionOn h ν δ P step i x

variable {R : H.Index → Type} (b : G.Algebra (H.values I ν δ) R)

theorem fold_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (G.args ν i c)) :
    h.fold ν δ b i (h.make ν δ i c xs) =
      b i c (fun j => Field.mapChildren ν δ (h.fold ν δ b) (G.field i c j) (xs j)) :=
  Proofs.fold_make h ν δ b i c xs

theorem fold_unique (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) =
      b i c (fun j => Field.mapChildren ν δ f (G.field i c j) (xs j))) :
    f = h.fold ν δ b :=
  Proofs.fold_unique h ν δ b f eqn

end Silmaril.Logic.Lem.Datatype.Group.Realizes

namespace Silmaril.Logic.Lem.Datatype.Field
open Core
variable {H : Header} {I : TypeModel} (ν : Sizes H.lengths) (δ : TyEnv H.params)

/-- Pointwise agreement on just the children of a field suffices. -/
theorem mapChildren_congr {R : H.Index → Type} {f g : (i : H.Index) → Val δ (H.self ν i) → R i}
    (s : Field H) (x : Val δ (s.type ν))
    (same : All ν δ (fun i v => f i v = g i v) s x) :
    mapChildren ν δ f s x = mapChildren ν δ g s x :=
  Group.Proofs.congr_map ν δ s x same

end Silmaril.Logic.Lem.Datatype.Field
