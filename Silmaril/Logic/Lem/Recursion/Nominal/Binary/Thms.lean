module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Binary.Tree

/-! # Strict descent and evaluation at both constructors -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tree
open Core
variable (a : Tree) {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 1)

theorem descent (l r : Val δ a.self) :
    Child h Fin.elim0 δ ⟨root, l⟩ ⟨root, a.ofNode h δ l r⟩ ∧
    Child h Fin.elim0 δ ⟨root, r⟩ ⟨root, a.ofNode h δ l r⟩ :=
  ⟨(child_make h Fin.elim0 δ _ root fork _).2 ⟨(0 : Fin 2), rfl⟩,
   (child_make h Fin.elim0 δ _ root fork _).2 ⟨(1 : Fin 2), rfl⟩⟩

variable (y : Ty 1) (m : Val δ (method y)) (op : Val δ (join y))

theorem at_leaf (v : Val δ param) : a.run h δ y m op (a.ofLeaf h δ v) = m v := by
  unfold run ofLeaf
  rw [h.fold_make Fin.elim0 δ (a.algebra δ y m op) root tip (fun _ => v)]
  rfl

theorem at_node (l r : Val δ a.self) :
    a.run h δ y m op (a.ofNode h δ l r) = op (a.run h δ y m op l) (a.run h δ y m op r) := by
  unfold run ofNode
  rw [h.fold_make Fin.elim0 δ (a.algebra δ y m op) root fork (Fin.cases l (fun _ => r))]
  rfl

theorem equations : a.Equations h δ y m op (a.run h δ y m op) :=
  ⟨a.at_leaf h δ y m op, a.at_node h δ y m op⟩

theorem unique (f : Val δ (a.self.arr y)) (eq : a.Equations h δ y m op f) : f = a.run h δ y m op :=
  Proofs.unique a h δ y m op f eq

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tree
