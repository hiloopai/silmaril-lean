module

public import Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

open Recursion.Spine.Ordered.Qualified.Lists (Dict select)
variable (isa inlineEq : Bool) (δ : TyEnv 1)
private abbrev Table (α : Type) := List α × (Dict α → List α → List α → List α)

private def test (dm : Dict (δ 0).carrier) (x : (δ 0).carrier) (ys : List (δ 0).carrier) : Bool :=
  (elem isa inlineEq).apply δ dm x ys

private def table (xs : List (δ 0).carrier) : Table (δ 0).carrier :=
  xs.foldr (fun x p => (x :: p.1, fun dm _ ys =>
    if test isa inlineEq δ dm x ys then p.2 dm p.1 ys else x :: p.2 dm p.1 ys)) ([], fun _ _ _ => [])

private theorem code (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier) :
    (minus isa inlineEq).apply δ dm xs ys = (table isa inlineEq δ xs).2 dm xs ys := by
  cases isa <;> cases inlineEq <;> lem_rfl

private theorem computes (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier) (zs : List (δ 0).carrier) :
    (table isa inlineEq δ xs).2 dm zs ys = xs.filter (fun x => !test isa inlineEq δ dm x ys) := by
  induction xs generalizing zs with
  | nil => rfl
  | cons x xs ih =>
    let p := table isa inlineEq δ xs
    change (if test isa inlineEq δ dm x ys then (table isa inlineEq δ xs).2 dm p.1 ys
      else x :: (table isa inlineEq δ xs).2 dm p.1 ys) = _
    rw [ih, List.filter_cons]
    cases test isa inlineEq δ dm x ys <;> rfl

private def lor : Bool → Bool → Bool :=
  let p := Recursion.Spine.Ordered.Qualified.Lists.operations.standard .hol (by lem_rfl)
  ((Shallow.value? p.development ["Bool", "||"] ⟨0, .arr .bool (.arr .bool .bool)⟩).get
    (by lem_rfl)).apply Fin.elim0

private theorem lor_eq (b c : Bool) : lor b c = (b || c) := by cases b <;> cases c <;> lem_rfl

private def scan {α : Type} (xs : List α) : List α × ((Bool → α → Bool) → Bool → List α → Bool) :=
  xs.foldr (fun x p => (x :: p.1, fun f b _ => p.2 f (f b x) p.1)) ([], fun _ b _ => b)

private theorem scan_eq {α : Type} (xs ys : List α) (f : Bool → α → Bool) (b : Bool) :
    (scan xs).2 f b ys = xs.foldl f b := by
  induction xs generalizing ys b with
  | nil => rfl
  | cons x xs ih => exact ih (scan xs).1 (f b x)

variable (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier)

private theorem test_eq (x : (δ 0).carrier) : test isa inlineEq δ dm x ys = ys.any (select isa inlineEq δ dm x) := by
  have eq : test isa inlineEq δ dm x ys = (scan ys).2 (fun b y => lor (select isa inlineEq δ dm x y) b) false ys := by
    cases isa <;> cases inlineEq <;> lem_rfl
  rw [eq, scan_eq]
  simp only [lor_eq, Library.Lists.Equations.any_eq]

theorem value :
    (minus isa inlineEq).apply δ dm xs ys = xs.filter (fun x => !ys.any (select isa inlineEq δ dm x)) := by
  refine (code ..).trans ((computes isa inlineEq δ dm xs ys xs).trans ?_)
  simp only [test_eq]

private theorem filter_iff {α : Type} (eq : α → α → Bool) :
    (∀ (xs ys : List α) x, x ∈ xs.filter (fun a => !ys.any (eq a)) ↔ x ∈ xs ∧ x ∉ ys) ↔
      Library.Lists.Equality.Structural eq := by
  constructor
  · intro h x y
    simpa using (h [x] [y] x).not
  · intro h xs ys x
    simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, Library.Lists.Equality.elem h]

theorem membership_iff :
    (∀ (xs ys : List (δ 0).carrier) x,
      x ∈ (show List (δ 0).carrier from (minus isa inlineEq).apply δ dm xs ys) ↔ x ∈ xs ∧ x ∉ ys) ↔
      Library.Lists.Equality.Structural (select isa inlineEq δ dm) := by
  have alg := funext fun l => funext fun r => value isa inlineEq δ dm l r
  rw [alg]
  exact filter_iff _

end
end Silmaril.Logic.Lem.Classes.Adapter.ListMinus.Proofs
