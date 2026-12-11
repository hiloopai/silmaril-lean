module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect.Proofs
open Variant (root)
open Core Datatype
variable {v : Variant} {b : Ty 0} {s : Field v.header} {I : TypeModel} (δ : TyEnv 0)
  {c : v.tag} (g : (i : v.header.Index) → Val δ (v.header.self Fin.elim0 i) → List (Val δ b))

private theorem slot (r : Read v b s) (x : Val δ (s.type Fin.elim0)) :
    r.folded δ (Field.mapChildren Fin.elim0 δ g s x) = r.eval δ standard (g root) x := by
  cases r with
  | item _ eq => subst b; rfl
  | child => rfl
  | each => rfl
  | paired a =>
    let ys : List (Val δ (a.val.erase Fin.elim0) × Val δ v.self) := x
    change ((ys.map (fun y => (y.1, g root y.2))).map Prod.snd).flatten =
      ((ys.map Prod.snd).map (g root)).flatten
    simp only [List.map_map, Function.comp_def]

private theorem clause (u : Clause v b c) (xs : Inputs (I := I) δ v c) :
    u.folded δ (fun j => Field.mapChildren Fin.elim0 δ g ((v.slots c).field j) (xs j)) =
      u.eval δ xs standard (g root) := by
  induction u with
  | nil => rfl
  | slot j r => exact slot δ g r (xs j)
  | append _ _ x y => exact congrArg₂ (· ++ ·) x y

private theorem occ (r : Read v b s) (x : Val δ (s.type Fin.elim0)) {y}
    (hy : y ∈ r.children δ x) : Occurs (H := v.header) (I := I) Fin.elim0 δ ⟨root, y⟩ s x := by
  cases r with
  | item => cases hy
  | child => exact congrArg (Sigma.mk root) (List.mem_singleton.mp hy)
  | each => exact Traversal.member (H := v.header) (I := I) Fin.elim0 δ root x hy
  | paired a =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact Traversal.member_snd (H := v.header) (I := I) Fin.elim0 δ (.atom a) root x hz

theorem descent (h : v.group.Realizes I) (u : Clause v b c) (xs : Inputs (I := I) δ v c) {y}
    (hy : y ∈ u.children δ xs) : Child h Fin.elim0 δ ⟨root, y⟩ ⟨root, h.make Fin.elim0 δ root c xs⟩ := by
  induction u with
  | nil => cases hy
  | slot j r => exact (child_make h Fin.elim0 δ _ root c xs).2 ⟨j, occ δ r (xs j) hy⟩
  | append _ _ a b => exact (List.mem_append.mp hy).elim a b

theorem local_on (u : Clause v b c) (xs : Inputs (I := I) δ v c) (f g : Val δ v.self → List (Val δ b))
    (same : ∀ y ∈ u.children δ xs, f y = g y) : u.eval δ xs standard f = u.eval δ xs standard g := by
  induction u with
  | nil => rfl
  | append _ _ a b =>
    exact congrArg₂ (· ++ ·) (a fun y h => same y (List.mem_append_left _ h))
      (b fun y h => same y (List.mem_append_right _ h))
  | slot j r =>
    suffices ∀ {s} (u : Read v b s) (x : Val δ (s.type Fin.elim0)),
        (∀ y ∈ u.children δ x, f y = g y) → u.eval δ standard f x = u.eval δ standard g x from
      this r (xs j) same
    intro s u x eq
    cases u with
    | item => rfl
    | child => exact eq x (List.mem_singleton.mpr rfl)
    | each => exact congrArg List.flatten (List.map_congr_left eq)
    | paired => exact congrArg List.flatten (List.map_congr_left eq)

variable (p : Program) (h : p.variant.group.Realizes I)

theorem equations : p.Equations δ h standard (p.run δ h) := by
  intro c xs
  unfold Program.run
  rw [h.fold_make Fin.elim0 δ (p.algebra δ) root c xs]
  exact clause δ _ (p.clauses c) xs

theorem unique (f : Val δ p.type) (eqn : p.Equations δ h standard f) : f = p.run δ h := by
  let g : (i : p.variant.header.Index) → Val δ (p.variant.header.self Fin.elim0 i) → List (Val δ p.item) :=
    Fin.cases f (fun j => j.elim0)
  have e := h.fold_unique Fin.elim0 δ (p.algebra (I := I) δ) g
  refine congrFun (e ?_) root
  intro i c xs
  have zero : i = root := Fin.eq_zero i
  subst i
  exact (eqn c xs).trans (clause δ g (p.clauses c) xs).symm

end Silmaril.Logic.Lem.Recursion.Nominal.Collect.Proofs
