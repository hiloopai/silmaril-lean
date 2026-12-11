module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tree.Proofs
open Core
variable (a : Tree) {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 1)
  (y : Ty 1) (m : Val δ (method y)) (op : Val δ (join y))

theorem unique (f : Val δ (a.self.arr y)) (eq : a.Equations h δ y m op f) : f = a.run h δ y m op := by
  let g : (i : a.header.Index) → Val δ (a.header.self Fin.elim0 i) → Val δ y :=
    Fin.cases f (fun j => j.elim0)
  have e := h.fold_unique Fin.elim0 δ (a.algebra δ y m op) g
  refine congrFun (e ?_) root
  intro i c xs
  have hi : i = root := Fin.eq_zero i
  subst i
  have hc : c = tip ∨ c = fork := (by decide : ∀ j : Fin 2, j = tip ∨ j = fork) c
  rcases hc with rfl | rfl
  · have hv : xs = fun _ => xs (0 : Fin 1) := funext fun j => by rw [Fin.eq_zero j]
    rw [hv]
    exact eq.1 (xs (0 : Fin 1))
  · let l := xs (0 : Fin 2)
    let r := xs (1 : Fin 2)
    have hv : xs = Fin.cases l (fun _ => r) := by
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl <;> rfl
    rw [hv]
    exact eq.2 l r

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Tree.Proofs
