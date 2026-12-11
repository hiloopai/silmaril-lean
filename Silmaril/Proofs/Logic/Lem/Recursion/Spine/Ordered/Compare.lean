module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 40000

private abbrev Fn (α : Type) := (α → α → Bool) → List α → List α → Bool

private def pick (δ : TyEnv 1) :
    List (δ 0).carrier → Fn (δ 0).carrier → ((δ 0).carrier → List (δ 0).carrier → Fn (δ 0).carrier) →
      Fn (δ 0).carrier :=
  letI := TypeModel.unit
  (inspect Hom.left Hom.right elt ty).value (Data.model.sum Lists.model) δ

private theorem pick_eq (δ : TyEnv 1) ys z c :
    pick δ ys z c = List.casesOn ys z c := by
  let _ := TypeModel.unit
  exact inspect_eval Hom.left Hom.right (Data.model.sum Lists.model) rfl rfl δ (emptyEnv δ)
    (a := elt) (r := ty) ys z c

private def conj (isa : Bool) : Bool → Bool → Bool := (conjunction isa).apply Fin.elim0

private theorem conj_eq (isa x y : Bool) : conj isa x y = (x && y) := by
  cases isa <;> cases x <;> cases y <;> lem_rfl

private def table (isa : Bool) (δ : TyEnv 1) (xs : List (δ 0).carrier) :
    List (δ 0).carrier × Fn (δ 0).carrier :=
  let yes : Fn _ := fun _ _ _ => true
  let no : Fn _ := fun _ _ _ => false
  let base := fun eq l r => pick δ r yes (fun _ _ => no) eq l r
  xs.foldr (fun x p => (x :: p.1, fun eq l r =>
    pick δ r no (fun y yt e _ _ => conj isa (e x y) (p.2 e p.1 yt)) eq l r)) ([], base)

private theorem code (isa : Bool) (δ : TyEnv 1) (eq : (δ 0).carrier → (δ 0).carrier → Bool)
    (xs ys : List (δ 0).carrier) :
    (value isa).apply δ eq xs ys = (table isa δ xs).2 eq xs ys := by cases isa <;> lem_rfl

private theorem table_value (isa : Bool) (δ : TyEnv 1) (eq : (δ 0).carrier → (δ 0).carrier → Bool)
    (xs l ys : List (δ 0).carrier) :
    (table isa δ xs).2 eq l ys = Classes.Examples.listEqualBy eq xs ys := by
  induction xs generalizing l ys with
  | nil =>
    unfold table
    simp only [List.foldr_nil, pick_eq]
    cases ys <;> rfl
  | cons x xs ih =>
    let p := table isa δ xs
    change pick δ ys _ (fun y yt e _ _ => conj isa (e x y) (p.2 e p.1 yt)) eq l ys = _
    rw [pick_eq]
    cases ys with
    | nil => rfl
    | cons y ys =>
      change conj isa (eq x y) ((table isa δ xs).2 eq p.1 ys) = _
      rw [conj_eq, ih]
      rfl

theorem linked (isa : Bool) (δ : TyEnv 1) :
    (value isa).apply δ = @Classes.Examples.listEqualBy (δ 0).carrier :=
  funext fun eq => funext fun xs => funext fun ys =>
    (code isa δ eq xs ys).trans (table_value isa δ eq xs xs ys)

theorem body_eq (isa : Bool) (δ : TyEnv 1) :
    @Term.value _ (types isa) _ _ (runtime isa) (body isa) δ = (value isa).apply δ := by cases isa <;> lem_rfl

theorem no_self (isa : Bool) : ∀ r ∈ ToHOL.refs (body isa), r.scheme ≠ ⟨1, ty⟩ := by
  cases isa <;> decide +kernel

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Proofs
