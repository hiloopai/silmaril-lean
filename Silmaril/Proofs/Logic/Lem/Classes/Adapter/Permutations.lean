module

public import Silmaril.Logic.Lem.Classes.Adapter.Permutations.Defs
public import Mathlib.Data.List.Permutation
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Permutations.Proofs
open Core
open Recursion.Spine.Ordered (inspect inspect_eval)
open Recursion.Spine.Ordered.Qualified.Lists (Dict elt distinctTy operations)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable {α β : Type}

-- The first component of every compiled spine is the unmodified tail.
private def table (step : α → List α → β → β) (z : β) (xs : List α) : List α × β :=
  xs.foldr (fun a p => (a :: p.1, step a p.1 p.2)) ([], z)

private theorem tail_eq (step : α → List α → β → β) (z : β) (xs : List α) :
    (table step z xs).1 = xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

private theorem step_eq (step : α → List α → β → β) (z : β) (x : α) (xs : List α) :
    (table step z (x :: xs)).2 = step x xs (table step z xs).2 :=
  congrArg (fun l => step x l (table step z xs).2) (tail_eq step z xs)

private def mapped (f : α → β) (xs : List α) : List β :=
  let step := fun (x : α) l (g : (α → β) → List α → List β) f _ => f x :: g f l
  (table step (fun _ _ => []) xs).2 f xs

private def appended (xs ys : List α) : List α :=
  let step := fun (x : α) l (g : List α → List α → List α) _ r => x :: g l r
  (table step (fun _ r => r) xs).2 xs ys

private def joined (xs : List (List α)) : List α :=
  let step := fun (x : List α) l (g : List (List α) → List α) _ => appended x (g l)
  (table step (fun _ => []) xs).2 xs

private theorem mapped_eq (f : α → β) (xs : List α) : mapped f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    dsimp only [mapped]
    rw [step_eq]
    exact congrArg (List.cons (f x)) ih

private theorem appended_eq (xs ys : List α) : appended xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    dsimp only [appended]
    rw [step_eq]
    exact congrArg (List.cons x) ih

private theorem joined_eq (xs : List (List α)) : joined xs = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    dsimp only [joined]
    rw [step_eq]
    change appended x (joined l) = _
    rw [appended_eq, ih, List.flatten_cons]

private def positions (x : α) (xs : List α) : List (List α) :=
  let step := fun (a : α) m (g : α → List α → List (List α)) k l =>
    (k :: l) :: mapped (List.cons a) (g k m)
  (table step (fun k _ => [[k]]) xs).2 x xs

private def enumerate (xs : List α) : List (List α) :=
  let step := fun (a : α) m (g : List α → List (List α)) _ => joined (mapped (positions a) (g m))
  (table step (fun l => [l]) xs).2 xs

private theorem positions_eq (x : α) (xs : List α) : positions x xs = List.permutations'Aux x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [positions]
    rw [step_eq]
    change (x :: y :: ys) :: mapped (List.cons y) (positions x ys) = _
    rw [mapped_eq, ih, List.permutations'Aux]

private theorem enumerate_eq (xs : List α) : enumerate xs = xs.permutations' := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [enumerate]
    rw [step_eq]
    change joined (mapped (positions x) (enumerate xs)) = _
    rw [joined_eq, mapped_eq, ih, show positions x = List.permutations'Aux x from funext (positions_eq x)]
    rfl

variable (isa : Bool) (δ : TyEnv 1) (d : Dict (δ 0).carrier)
  (x : (δ 0).carrier) (xs ys : List (δ 0).carrier)

theorem insert_value : (insert isa).apply δ x xs = List.permutations'Aux x xs := by
  rw [← positions_eq]
  cases isa <;> lem_rfl

theorem perms_value : (perms isa).apply δ xs = xs.permutations' := by
  rw [← enumerate_eq]
  cases isa <;> lem_rfl

private def bools := operations.standard .hol (by lem_rfl)
private def neg : Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "not"] ⟨0, .arr .bool .bool⟩).get (by lem_rfl)).apply Fin.elim0
private def land : Bool → Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by lem_rfl)).apply Fin.elim0
private theorem neg_eq (b : Bool) : neg b = !b := by cases b <;> lem_rfl
private theorem land_eq (b c : Bool) : land b c = (b && c) := by cases b <;> cases c <;> lem_rfl

private def lor : Bool → Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "||"] ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by lem_rfl)).apply Fin.elim0
private theorem lor_eq (b c : Bool) : lor b c = (b || c) := by cases b <;> cases c <;> lem_rfl

private def scan (f : α → Bool) (xs : List α) (b := false) : Bool :=
  let step := fun x l (g : (Bool → α → Bool) → Bool → List α → Bool) f b _ => g f (f b x) l
  (table step (fun _ b _ => b) xs).2 (fun a x => lor (f x) a) b xs

private theorem scan_eq (f : α → Bool) (xs : List α) (b : Bool) :
    scan f xs b = (xs.any f || b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [scan]
    rw [step_eq]
    change scan f xs (lor (f x) b) = _
    rw [ih, lor_eq, List.any_cons]
    cases f x <;> cases xs.any f <;> rfl

private abbrev CheckFn (α : Type) := Dict α → List α → Bool

private def choose (ys : List (δ 0).carrier) (z c : CheckFn (δ 0).carrier) : CheckFn (δ 0).carrier :=
  letI := TypeModel.unit
  (inspect Hom.left Hom.right elt distinctTy).value (Data.model.sum Lists.model) δ ys z (fun _ _ => c)

private theorem choose_eq (ys : List (δ 0).carrier) (z c : CheckFn (δ 0).carrier) :
    choose δ ys z c = List.casesOn ys z (fun _ _ => c) := by
  let _ := TypeModel.unit
  exact inspect_eval Hom.left Hom.right (Data.model.sum Lists.model) rfl rfl δ (Recursion.emptyEnv δ)
    (a := elt) (r := distinctTy) ys z (fun _ _ => c)

private def distinctStep (x : (δ 0).carrier) (tl : List (δ 0).carrier) (f : CheckFn (δ 0).carrier) :=
  choose δ tl (fun _ _ => true) (fun dm _ =>
    land (neg (scan (dm.1 x) tl)) (f dm tl))

private def checkRows : Bool :=
  (table (distinctStep δ) (fun _ _ => true) xs).2 d xs

private theorem distinct_code : (distinct isa).apply δ d xs = checkRows δ d xs := by
  cases isa <;> lem_rfl

theorem distinct_value :
    (distinct isa).apply δ d xs = Library.Lists.Equality.allDistinct d.1 xs := by
  rw [distinct_code]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold checkRows
    rw [step_eq, distinctStep, choose_eq]
    cases xs with
    | nil => rfl
    | cons y ys =>
      change land (neg (scan (d.1 x) (y :: ys))) (checkRows δ d (y :: ys)) = _
      rw [land_eq, neg_eq, scan_eq, Bool.or_false, ih]
      rfl

private theorem test_code :
    (test isa).apply δ d xs ys =
      scan (α := List (δ 0).carrier) ((Recursion.Spine.Ordered.Compare.value isa).apply δ d.1 xs) (enumerate ys) := by
  cases isa <;> lem_rfl

theorem test_value :
    (test isa).apply δ d xs ys = ys.permutations'.any (Examples.listEqualBy d.1 xs) := by
  refine (test_code isa δ d xs ys).trans ?_
  rw [Recursion.Spine.Ordered.Compare.linked]
  change scan (Examples.listEqualBy d.1 xs) (enumerate ys) false = _
  rw [scan_eq, Bool.or_false, enumerate_eq]

end
end Silmaril.Logic.Lem.Classes.Adapter.Permutations.Proofs
