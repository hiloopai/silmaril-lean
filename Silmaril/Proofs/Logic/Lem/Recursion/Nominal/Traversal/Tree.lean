module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Tree.Proofs
open Core
variable (a : Tree) {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 0)

theorem ofLeaf (p : Val δ a.result) : a.run h δ (a.ofLeaf h δ p) = p := by
  unfold run Tree.ofLeaf
  rw [h.fold_make Fin.elim0 δ (a.algebra δ) root tip (fun _ => p)]
  rfl

theorem ofNode (xs : List (Val δ a.edge)) (x : Val δ a.arg) :
    a.run h δ (a.ofNode h δ xs) x = xs.all (fun y => a.run h δ y.2 x) := by
  unfold run Tree.ofNode
  rw [h.fold_make Fin.elim0 δ (a.algebra δ) root fork (fun _ => xs)]
  change (xs.map (fun y => (y.1, a.run h δ y.2))).all (fun z => z.2 x) = _
  exact List.all_map

theorem unique (all : Val δ (All.ty a.edge)) (law : ∀ p xs, all p xs = List.all xs p)
    (f : Val δ a.type) (eqn : a.Equations h δ all f) : f = a.run h δ := by
  let g : (i : a.header.Index) → Val δ (a.header.self Fin.elim0 i) → Val δ a.result :=
    Fin.cases f (fun j => j.elim0)
  have e := h.fold_unique Fin.elim0 δ (a.algebra (I := I) δ) g
  refine congrFun (e ?_) root
  intro i c xs
  have hi : i = root := Fin.eq_zero i
  subst i
  have hc : c = tip ∨ c = fork := (by decide : ∀ i : Fin 2, i = tip ∨ i = fork) c
  rcases hc with rfl | rfl
  · have hv : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
    rw [hv]
    exact funext (eqn.1 (xs (0 : Fin 1)))
  · have hv : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
    rw [hv]
    funext x
    let ys : List (Val δ a.edge) := xs (0 : Fin 1)
    change f (a.ofNode h δ ys) x = (ys.map (fun y => (y.1, f y.2))).all (fun z => z.2 x)
    rw [eqn.2]
    refine (law _ _).trans ?_
    symm
    exact List.all_map

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Tree.Proofs
