module

public import Silmaril.Logic.Lem.Recursion.Nominal.Count.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Nominal.Count.Proofs

open Core

variable {old : List TypeCtor} {I : TypeModel} (h : (family old).Realizes I) (δ : TyEnv 1)

theorem decreases : (group old).Decreases h.model (order h δ).rel := by
  rintro ⟨i, x⟩
  simp only [Group.frame, group, Rules.select, Clause.plain, body, Body.calls, Term.eval, test, child]
  change (if h.test Fin.elim0 δ root node x then _ else True)
  split
  next hit =>
    have sub (j : Fin 2) : Child h Fin.elim0 δ ⟨root, h.select Fin.elim0 δ root node x j⟩ ⟨root, x⟩ :=
      child_select h Fin.elim0 δ root node x hit j _ rfl
    exact ⟨sub 0, fun _ => ⟨sub 1, fun _ => True.intro⟩⟩
  next => exact True.intro

theorem equations (q : Table sig δ Id) (ok : (group old).Solves h.model q) :
    Equations h δ (fun x => q ⟨0, x⟩) := by
  have ev (x : Val δ tree) :
      q ⟨0, x⟩ = if h.test Fin.elim0 δ root node x then
        fun m plus => plus (q ⟨0, h.select Fin.elim0 δ root node x (0 : Fin 2)⟩ m plus)
          (q ⟨0, h.select Fin.elim0 δ root node x (1 : Fin 2)⟩ m plus)
      else fun m _ => m (h.select Fin.elim0 δ root leaf x (0 : Fin 1)) :=
    (congrFun ok ⟨0, x⟩).symm
  constructor <;> intro xs m plus <;> dsimp only
  · erw [ev, h.test_make Fin.elim0 δ root leaf xs node, ite_eq_right Bool.false_ne_true, h.select_make]
  · erw [ev, h.test_make Fin.elim0 δ root node xs node, ite_eq_left rfl, h.select_make]

theorem fold_eq (q : Val δ tree → Val δ result) (ok : Equations h δ q)
    (x : Val δ tree) (m : Val δ method) (plus : Nat → Nat → Nat) :
    q x m plus = h.fold Fin.elim0 δ (algebra δ m plus) root x := by
  let f : (i : (header old).Index) → Val δ ((header old).self Fin.elim0 i) → Nat :=
    Fin.cases (fun x => q x m plus) (fun j => j.elim0)
  have eq : f = h.fold Fin.elim0 δ (algebra δ m plus) := by
    apply h.fold_unique
    intro i
    refine Fin.cases ?_ (fun j => j.elim0) i
    intro c
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) c <;> intro xs
    · exact ok.1 xs m plus
    · exact ok.2 xs m plus
  exact congrFun (congrFun eq root) x

theorem solves (q : Table sig δ Id) (ok : Equations h δ (fun x => q ⟨0, x⟩)) :
    (group old).Solves h.model q := by
  let u := (group old).evalWF h.model δ (order h δ).wf (decreases h δ)
  have hu : (group old).Solves h.model u :=
    (group old).evalWF_solves h.model δ (order h δ).wf (decreases h δ)
  have eq : q = u := by
    funext key
    obtain ⟨i, x⟩ := key
    have zero : i = 0 := Subsingleton.elim _ _
    subst i
    apply funext; intro m
    apply funext; intro p
    exact (fold_eq h δ _ ok x m p).trans (fold_eq h δ _ (equations h δ u hu) x m p).symm
  rw [eq]
  exact hu

end Silmaril.Logic.Lem.Recursion.Nominal.Count.Proofs
