module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Defs
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Proofs
open Core
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def bools := operations.standard .hol (by lem_rfl)
private def neg : Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "not"] ⟨0, .arr .bool .bool⟩).get (by lem_rfl)).apply Fin.elim0
private def land : Bool → Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by lem_rfl)).apply Fin.elim0
private def lor : Bool → Bool → Bool :=
  ((Shallow.value? bools.development ["Bool", "||"] ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by lem_rfl)).apply Fin.elim0

private theorem neg_eq (b : Bool) : neg b = !b := by cases b <;> lem_rfl
private theorem land_eq (b c : Bool) : land b c = (b && c) := by cases b <;> cases c <;> lem_rfl
private theorem lor_eq (b c : Bool) : lor b c = (b || c) := by cases b <;> cases c <;> lem_rfl

private abbrev Fn (α : Type) := Dict α → List α → List α → Bool

private def pick (δ : TyEnv 1) :
    List (δ 0).carrier → Fn (δ 0).carrier → ((δ 0).carrier → List (δ 0).carrier → Fn (δ 0).carrier) →
      Fn (δ 0).carrier :=
  letI := TypeModel.unit
  (inspect Hom.left Hom.right elt prefixTy).value (Data.model.sum Lists.model) δ

private theorem pick_eq (δ : TyEnv 1) ys z c :
    pick δ ys z c = List.casesOn ys z c := by
  let _ := TypeModel.unit
  exact inspect_eval Hom.left Hom.right (Data.model.sum Lists.model) rfl rfl δ (emptyEnv δ)
    (a := elt) (r := prefixTy) ys z c

variable (isa inlineEq : Bool) (δ : TyEnv 1)

private def prefixTable (xs : List (δ 0).carrier) : List (δ 0).carrier × Fn (δ 0).carrier :=
  let yes : Fn _ := fun _ _ _ => true
  let no : Fn _ := fun _ _ _ => false
  let z := fun d l r => pick δ r yes (fun _ _ => yes) d l r
  xs.foldr (fun x p => (x :: p.1, fun d l r =>
    pick δ r no (fun y ys dm _ _ => land (select isa inlineEq δ dm x y) (p.2 dm p.1 ys)) d l r)) ([], z)

private def scan {α : Type} (xs : List α) : List α × ((Bool → α → Bool) → Bool → List α → Bool) :=
  xs.foldr (fun x p => (x :: p.1, fun f b _ => p.2 f (f b x) p.1)) ([], fun _ b _ => b)

private def distinctTable (xs : List (δ 0).carrier) :
    List (δ 0).carrier × (Dict (δ 0).carrier → List (δ 0).carrier → Bool) :=
  xs.foldr (fun x p => (x :: p.1, fun dm _ =>
    let test := fun b y => lor (select isa inlineEq δ dm x y) b
    land (neg ((scan p.1).2 test false p.1)) (p.2 dm p.1))) ([], fun _ _ => true)

variable (dm : Dict (δ 0).carrier) (xs ys : List (δ 0).carrier)

private theorem prefix_code :
    (pre isa inlineEq).apply δ dm xs ys = (prefixTable isa inlineEq δ xs).2 dm xs ys := by
  cases isa <;> cases inlineEq <;> lem_rfl

private theorem distinct_code :
    (nodup isa inlineEq).apply δ dm xs = (distinctTable isa inlineEq δ xs).2 dm xs := by
  cases isa <;> cases inlineEq <;> lem_rfl

private theorem prefix_eq (l : List (δ 0).carrier) :
    (prefixTable isa inlineEq δ xs).2 dm l ys = Library.Lists.Equality.isPrefixOf (select isa inlineEq δ dm) xs ys := by
  induction xs generalizing l ys with
  | nil =>
    simp only [prefixTable, List.foldr_nil, pick_eq]
    cases ys <;> rfl
  | cons x xs ih =>
    let p := prefixTable isa inlineEq δ xs
    change pick δ ys _ (fun y yt d _ _ => land (select isa inlineEq δ d x y) (p.2 d p.1 yt)) dm l ys = _
    rw [pick_eq]
    cases ys with
    | nil => rfl
    | cons y yt =>
      change land (select isa inlineEq δ dm x y) ((prefixTable isa inlineEq δ xs).2 dm p.1 yt) = _
      rw [land_eq, ih]
      rfl

private theorem scan_eq {α : Type} (xs ys : List α) (f : Bool → α → Bool) (b : Bool) :
    (scan xs).2 f b ys = xs.foldl f b := by
  induction xs generalizing ys b with
  | nil => rfl
  | cons x xs ih => exact ih (scan xs).1 (f b x)

private theorem distinct_eq :
    (distinctTable isa inlineEq δ xs).1 = xs ∧
    (distinctTable isa inlineEq δ xs).2 dm ys = Library.Lists.Equality.allDistinct (select isa inlineEq δ dm) xs := by
  induction xs generalizing ys with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    let p := distinctTable isa inlineEq δ xs
    have h : p.1 = xs := (ih xs).1
    refine ⟨congrArg (List.cons x) h, ?_⟩
    change land (neg ((scan p.1).2 _ false p.1)) ((distinctTable isa inlineEq δ xs).2 dm p.1) = _
    rw [land_eq, neg_eq, h, (ih xs).2, scan_eq]
    simp only [lor_eq, Library.Lists.Equations.any_eq, Library.Lists.Equality.allDistinct]

theorem prefix_value :
    (pre isa inlineEq).apply δ dm xs ys = Library.Lists.Equality.isPrefixOf (select isa inlineEq δ dm) xs ys :=
  (prefix_code ..).trans (prefix_eq isa inlineEq δ dm xs ys xs)

theorem distinct_value :
    (nodup isa inlineEq).apply δ dm xs = Library.Lists.Equality.allDistinct (select isa inlineEq δ dm) xs :=
  (distinct_code ..).trans (distinct_eq isa inlineEq δ dm xs xs).2

private def site : Elaboration.Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.path = ["Basic_classes"] ∧ p = Library.Basic.structuralSite)
  | _ => false

private theorem realized : Library.Basic.Op.structural.Realized (world isa true).frame := by
  have ok : (project isa true).development.files.jobs.any site := by cases isa <;> lem_rfl
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact ((project isa true).structural mem scope).2

theorem selected : Library.Lists.Equality.Structural (select isa true δ dm) :=
  (realized isa).shallow (equ isa) (by cases isa <;> lem_rfl) δ

end
end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Proofs
