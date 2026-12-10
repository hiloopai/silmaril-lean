module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
import all Silmaril.Proofs.Logic.Lem.Sugar.Standard.Naturals
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.List.Sort.Basic

/-! # Source equivalences for nested unrestricted and restricted quantifiers

The conversion lemmas expose Boolean conditionals and folds of the linked
terms. Each use of the abstract symbol is then discharged by `every_spec`.
-/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical.Proofs
open scoped Silmaril.Logic.Lem.Shallow
open Core Elaboration

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

private def every {D : TypeModel} (model : Lem.Standard.Predicates D)
    (A : HOL.Pointed) : (A.carrier → Bool) → Bool := model.val _ .all (fun _ => A)

private theorem every_spec {D : TypeModel} (model : Lem.Standard.Predicates D)
    (A : HOL.Pointed) (p : A.carrier → Bool) :
    every model A p = true ↔ ∀ x, p x = true := by
  rw [every, model.property]
  simp only [Indreln.Compile.quantifierModel, decide_eq_true_eq]
  rfl

private abbrev full := q (linked t ok q).prepared.types

private theorem covers_eq (A B : HOL.Pointed) (r : A.carrier → B.carrier → Bool) :
    covers t ok q A B r = every (full t ok q) A (fun x =>
      if every (full t ok q) B (fun y => if r x y then false else true) then false else true) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem covers_spec (A B : HOL.Pointed) (r : A.carrier → B.carrier → Bool) :
    covers t ok q A B r = true ↔ ∀ x, ∃ y, r x y = true := by
  rw [covers_eq, every_spec]
  simp [← Bool.not_eq_true, every_spec]

private def neg (x : Bool) := if x then false else true
private def singleton (x n : Nat) := neg (if neg (decide (x = n)) then true else false)
private def members (p : Nat → Bool) (n : Nat) :=
  neg (every (full t ok q) ⟨Nat, 0⟩ fun x =>
    neg ((if p x then singleton x else fun _ => false) n))

private theorem inside_eq (p f : Nat → Bool) :
    inside t ok q p f = every (full t ok q) ⟨Nat, 0⟩ (fun n =>
      if members t ok q p n then f n else true) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem neg_true (v : Bool) : neg v = true ↔ ¬ v = true := by cases v <;> decide

private theorem miss (p : Nat → Bool) (x n : Nat) :
    neg ((if p x then singleton x else fun _ => false) n) = true ↔ ¬ (p x = true ∧ x = n) := by
  cases p x <;> simp [singleton, neg]

private theorem members_eq (p : Nat → Bool) (n : Nat) :
    members t ok q p n = p n := by
  apply Bool.eq_iff_iff.mpr
  rw [members, neg_true, every_spec]
  simp [miss]

theorem inside_spec (p f : Nat → Bool) :
    inside t ok q p f = true ↔ ∀ n, p n = true → f n = true := by
  rw [inside_eq, every_spec]
  simp [members_eq, imp_iff_not_or]

namespace Rows
open Logical.Rows

private abbrev model := q (Logical.Rows.linked t ok q).prepared.types

-- Match the reductions of a literal and of the test for the nested tuple.
private def allList {α} (p : α → Bool) (xs : List α) :=
  xs.foldr (fun x b => if p x then b else false) true
private def row (a b x : Nat) := neg (allList (fun n => neg (decide (n = x))) [a,b])

private def allowed {D} (M : Lem.Standard.Predicates D) (p m : Nat → Bool) :=
  every M ⟨Nat, 0⟩ fun n => if m n then p n else true

private def active (x : Bool) := if (if decide (x = true) then true else false) then true else false

private theorem expand (p : Nat → Bool) (xs : List Row) :
    Logical.Rows.bound t ok q p xs = allList (fun z =>
      if active z.1 then allList (allowed (model t ok q) p) [row z.2.1 z.2.2] else true) xs := by
  rcases ok with rfl | rfl <;> lem_rfl

-- The generated comparison of nominal sets quantifies over Boolean observations.
private def same {D} (M : Lem.Standard.Predicates D) (r s : Nat → Bool) :=
  every M ⟨(Nat → Bool) → Bool, fun _ => false⟩ (fun p => if p r then p s else true)

private def singleton {D} (M : Lem.Standard.Predicates D) (r : Nat → Bool) (x : Nat) (pair : (Nat → Bool) × Nat) :=
  neg (if neg (if same M r pair.1 then decide (x = pair.2) else false) then true else false)

private def hit {D} (M : Lem.Standard.Predicates D) (p m : Nat → Bool) (n : Nat) (r : Nat → Bool) :=
  neg (every M ⟨Nat, 0⟩ fun x => if r x then
    neg ((if p x then singleton M r x else fun _ => false) (m,n)) else true)

private theorem expand_image (p : Nat → Bool) (xs : List Row) (m : Nat → Bool) (n : Nat) :
    graph t ok q p xs m n = neg (allList (fun z =>
      neg ((if active z.1 then fun y : (Nat → Bool) × Nat =>
        neg (allList (fun r => neg (hit (model t ok q) p y.1 y.2 r)) [row z.2.1 z.2.2])
        else fun _ => false) (m,n))) xs) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem allList_spec {α} (p : α → Bool) (xs : List α) :
    allList p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [allList]
  | cons x xs ih =>
    change (if p x then allList p xs else false) = true ↔ _
    cases h : p x <;> simp [h, ih]

private theorem row_eq (a b : Nat) : row a b = two a b := by
  funext n
  apply Bool.eq_iff_iff.mpr
  simp [row, neg_true, allList_spec, two]
  grind

private theorem allowed_spec {D} (M : Lem.Standard.Predicates D) (p : Nat → Bool) (a b : Nat) :
    allowed M p (row a b) = true ↔ p a = true ∧ p b = true := by
  rw [allowed, every_spec, row_eq]
  simp [two]
  grind

private theorem active_eq (x : Bool) : active x = x := by cases x <;> rfl

theorem bound_spec (p : Nat → Bool) (xs : List Row) :
    Logical.Rows.bound t ok q p xs = true ↔
      ∀ a b, (true,a,b) ∈ xs → p a = true ∧ p b = true := by
  rw [expand, allList_spec]
  simp [active_eq, allList_spec, allowed_spec, Prod.forall, Bool.forall_bool]

private theorem same_spec {D} (M : Lem.Standard.Predicates D) (r s : Nat → Bool) : same M r s = true ↔ r = s := by
  rw [same, every_spec]
  constructor
  · intro h
    classical
    simpa using h (fun u => decide (r = u))
  · rintro rfl p
    cases p r <;> rfl

private theorem singleton_spec {D} (M : Lem.Standard.Predicates D) (r m : Nat → Bool) (x n : Nat) :
    singleton M r x (m,n) = true ↔ r = m ∧ x = n := by
  simp [singleton, neg_true, same_spec]

private theorem hit_spec {D} (M : Lem.Standard.Predicates D) (p m r : Nat → Bool) (n : Nat) :
    hit M p m n r = true ↔ m = r ∧ r n = true ∧ p n = true := by
  rw [hit, neg_true, every_spec]
  simp [ite_apply, neg_true, singleton_spec]
  grind

theorem graph_spec (p : Nat → Bool) (xs : List Row) (m : Nat → Bool) (n : Nat) :
    graph t ok q p xs m n = true ↔
      ∃ a b, (true,a,b) ∈ xs ∧ m = two a b ∧ (n = a ∨ n = b) ∧ p n = true := by
  rw [expand_image, neg_true, allList_spec]
  simp [neg_true, ite_apply, active_eq, allList_spec, hit_spec, row_eq, two]

end Rows

namespace Backend
open Logical.Backend Logical.Backend.Proofs
open Proofs.Rows

private abbrev interpretation := q (Logical.Backend.linked t ok q).prepared.types

private def inputs (test : Test) :=
  let k := num t ok q test
  [row (k 1) (k 2), row (k 3) (k 4), row (k 5) (k 6)]

private def guardLt (test : Test) (x : Nat) := lt t ok q test x (num t ok q test 5)

private theorem expandUniversal :
    (universal t ok q).apply Fin.elim0 =
      allList (allowed (interpretation t ok q) (guardLt t ok q .universal)) (inputs t ok q .universal) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem expandImage (m : Nat → Bool) (n : Nat) :
    contains t ok q m n = neg (allList
      (fun r => neg (hit (interpretation t ok q) (guardLt t ok q .image) m n r))
      (inputs t ok q .image)) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem universal_false : (universal t ok q).apply Fin.elim0 = false := by
  apply Bool.eq_false_iff.mpr
  rw [expandUniversal, ne_eq, allList_spec]
  simp [inputs, numeral_spec, allowed_spec, guardLt, lt_spec]

theorem contains_iff (m : Nat → Bool) (n : Nat) :
    contains t ok q m n = true ↔
      (m = Logical.Rows.two 1 2 ∧ (n = 1 ∨ n = 2)) ∨
      (m = Logical.Rows.two 3 4 ∧ (n = 3 ∨ n = 4)) := by
  rw [expandImage, neg_true, allList_spec]
  simp [inputs, numeral_spec, neg_true, hit_spec, row_eq, Logical.Rows.two, guardLt, lt_spec]
  grind

end Backend
end Silmaril.Logic.Lem.Sugar.Standard.Logical.Proofs
