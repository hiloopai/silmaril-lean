module

public import Silmaril.SSA.IndexedProducts.Shapes

public section

namespace Silmaril.Proofs.SSA.IndexedProducts

open Silmaril.SSA.IndexedProducts

universe u v w
variable {p : Profile} {α : Type u} {β : Type v} {τ : Type w}

theorem expand_quote (p : Profile) (t : Ty α) : (Shape.quote p t).expand = t := by
  induction t with
  | base | unit | empty => rfl
  | product _ _ ha hb => exact congrArg₂ Ty.product ha hb
  | coprod _ _ ha hb => exact congrArg₂ Ty.coprod ha hb

theorem eval_expand (D : Ty.Algebra τ) (f : α → τ) (t : Shape p α) :
    Ty.fold D f t.expand = t.eval D f := by
  induction t with
  | atom => rfl
  | prod _ a ih =>
    exact (fold_map (Ty.fold D f) .unit .product D.product (fun _ _ => rfl)
      (fun i => (a i).expand)).trans (congrArg (fold D.unit D.product) (funext ih))
  | sum _ a ih =>
    exact (fold_map (Ty.fold D f) .empty .coprod D.coprod (fun _ _ => rfl)
      (fun i => (a i).expand)).trans (congrArg (fold D.empty D.coprod) (funext ih))

theorem expand_subst (f : α → Shape p β) (t : Shape p α) :
    (t.subst f).expand = t.expand.bind (fun a => (f a).expand) := by
  let g := fun s : Ty α => s.bind (fun a => (f a).expand)
  induction t with
  | atom => rfl
  | prod _ a ih =>
    exact (congrArg (fold .unit Ty.product) (funext ih)).trans
      (fold_map g .unit .product .product (fun _ _ => rfl) (fun i => (a i).expand)).symm
  | sum _ a ih =>
    exact (congrArg (fold .empty Ty.coprod) (funext ih)).trans
      (fold_map g .empty .coprod .coprod (fun _ _ => rfl) (fun i => (a i).expand)).symm

end Silmaril.Proofs.SSA.IndexedProducts
