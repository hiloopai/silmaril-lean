module

public import Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend
import all Silmaril.Proofs.Logic.Lem.Sugar.Standard.Naturals
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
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

-- The comparison of parameters and nominal sets quantifies over Boolean observations.
private def same {D} (M : Lem.Standard.Predicates D) {α : Type} (r s : α) :=
  every M ⟨α → Bool, fun _ => false⟩ (fun p => if p r then p s else true)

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

private theorem same_spec {D} (M : Lem.Standard.Predicates D) {α : Type} (r s : α) : same M r s = true ↔ r = s := by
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

namespace Projection
open Logical.Projection

private abbrev D := (Logical.Projection.linked t ok q).prepared.types
private def ref := ((Logical.Projection.linked t ok q).prepared.groups.lookupField rfl ["Basic_exprs", "fn1"]).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

-- Reproduce the linker's length-free anchor and empty argument
-- vector. Neither vector has an accessible index in this declaration.
private def focus : Datatype.Adapter.Focus (D t ok q) 0 :=
  let g := ref t ok q
  g.1.focus g.2.index g.2.record.tag Datatype.Adapter.anchor (fun _ => .bool)

private def slot : (focus t ok q).Slot := (ref t ok q).2.slot

private theorem field (j : (focus t ok q).Slot) : (focus t ok q).fields j = .nat := by
  have len : (focus t ok q).Slot = Fin 1 := by rcases ok with rfl | rfl <;> lem_rfl
  have : Subsingleton (focus t ok q).Slot := len.symm ▸ inferInstanceAs (Subsingleton (Fin 1))
  rw [Subsingleton.elim j (slot t ok q)]
  rcases ok with rfl | rfl <;> lem_rfl

private abbrev δ := (focus t ok q).params Fin.elim0
private abbrev receiver := @Ty.denote _ (D t ok q) (δ t ok q)
  ((focus t ok q).law.self (focus t ok q).index (focus t ok q).sizes)

private def fields (k : Nat) : @Curried.Args _ (D t ok q) _ (δ t ok q) (focus t ok q).fields :=
  let _ := D t ok q
  fun j => cast (congrArg (Val (δ t ok q)) (field t ok q j).symm) k

private def mk (k : Nat) : (receiver t ok q).carrier :=
  let _ := D t ok q
  let b := focus t ok q
  let env := δ t ok q
  let build := b.law.make b.index b.sizes env b.tag
  let self := b.law.self b.index b.sizes
  Curried.uncurry env b.fields self (Curried.curry env b.fields self build) (fields t ok q k)

private def get (x : (receiver t ok q).carrier) : Nat :=
  let _ := D t ok q
  let b := focus t ok q
  let j := slot t ok q
  cast (congrArg (Val (δ t ok q)) (field t ok q j))
    (b.law.select b.index b.sizes (δ t ok q) b.tag x j)

private theorem get_mk (n : Nat) : get t ok q (mk t ok q n) = n := by
  let b := focus t ok q
  have h := (b.law.match_iff b.index b.sizes (δ t ok q) b.tag _ (fields t ok q n)).mp rfl
  simp only [get, mk, Curried.uncurry_curry]
  rw [h.2]
  exact (cast_cast _ _ n).trans (cast_eq _ n)

private theorem expand (n : Nat) :
    Logical.Projection.contains t ok q n = neg (every (q (D t ok q)) (receiver t ok q) (fun r =>
      neg ((if Rows.same (q (D t ok q)) r (mk t ok q (Logical.Projection.Proofs.num t ok q 2))
        then singleton (get t ok q r) else fun _ => false) n))) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem hit (x n : Nat) : singleton x n = true ↔ n = x := by
  rw [eq_comm (a := n)]
  simp [singleton, neg_true]

theorem contains_iff (n : Nat) : Logical.Projection.contains t ok q n = true ↔ n = 2 := by
  rw [expand, neg_true, every_spec, Logical.Projection.Proofs.num_spec]
  simp [ite_apply, neg_true, Rows.same_spec, hit, get_mk]

end Projection

private def noWitness (A : HOL.Pointed) (x : Bool) :=
  neg (neg (every (q (Unused.linked t ok q).prepared.types) A (fun _ => neg x)))

private theorem unused_eq (A : HOL.Pointed) :
    Unused.holds t ok q A = neg (if noWitness t ok q A false then noWitness t ok q A true else false) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem unused_true (A : HOL.Pointed) : Unused.holds t ok q A = true := by
  rw [unused_eq]
  have : Nonempty A.carrier := ⟨A.point⟩
  simp [neg_true, noWitness, every_spec]

namespace Basic
open Logical.Basic Proofs.Rows

private abbrev model (e : Logical.Basic.Example) := q (Logical.Basic.linked t ok q e).prepared.types

private def single (e : Bool) := neg (if neg e then true else false)

private theorem all_eq (A : HOL.Pointed) (x : A.carrier) :
    Logical.Basic.members t ok q (test48 t ok q) A x =
      neg (every (model t ok q .test48) A (fun y => neg (single (same (model t ok q .test48) y x)))) := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem explicit_eq (A : HOL.Pointed) :
    Logical.Basic.members t ok q (test49 t ok q) A = Logical.Basic.members t ok q (test48 t ok q) A := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem empty (A : HOL.Pointed) (x : A.carrier) :
    Logical.Basic.members t ok q (test53 t ok q) A x = false := by
  rcases ok with rfl | rfl <;> lem_rfl

private def one {D} (M : Lem.Standard.Predicates D) (A B : HOL.Pointed)
    (a x : A.carrier) (b y : B.carrier) :=
  single (if same M a x then same M b y else false)

private theorem expandPlane (A B : HOL.Pointed) (x : A.carrier) (y : B.carrier) :
    plane t ok q A B (x,y) =
      neg (every (model t ok q .test50) A (fun a => neg (neg (every (model t ok q .test50) B
        (fun b => neg (one (model t ok q .test50) A B a x b y)))))) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem expandProduct (A B : HOL.Pointed) (s : A.carrier → Bool) (bs : List B.carrier)
    (x : A.carrier) (y : B.carrier) :
    product t ok q A B s bs (x,y) =
      neg (every (model t ok q .test51) A (fun a => if s a then neg (neg (allList
        (fun b => neg (one (model t ok q .test51) A B a x b y)) bs)) else true)) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem single_spec (e : Bool) : single e = true ↔ e = true := by
  cases e <;> decide

theorem full (A : HOL.Pointed) (x : A.carrier) : Logical.Basic.members t ok q (test48 t ok q) A x = true := by
  rw [all_eq, neg_true, every_spec]
  simp [neg_true, single_spec, same_spec]

private theorem one_spec {D} (M : Lem.Standard.Predicates D) (A B : HOL.Pointed)
    (a x : A.carrier) (b y : B.carrier) : one M A B a x b y = true ↔ a = x ∧ b = y := by
  simp [one, single_spec, same_spec]

theorem plane_full (A B : HOL.Pointed) (x : A.carrier) (y : B.carrier) :
    plane t ok q A B (x,y) = true := by
  rw [expandPlane, neg_true, every_spec]
  simp [neg_true, every_spec, one_spec]

theorem product_iff (A B : HOL.Pointed) (s : A.carrier → Bool) (bs : List B.carrier)
    (x : A.carrier) (y : B.carrier) :
    product t ok q A B s bs (x,y) = true ↔ s x = true ∧ y ∈ bs := by
  rw [expandProduct, neg_true, every_spec]
  simp [neg_true, allList_spec, one_spec]

theorem seconds_eq (X A B : HOL.Pointed) (x : X.carrier) (xs : List (A.carrier × B.carrier)) :
    seconds t ok q X A B x xs = xs.map Prod.snd := by
  have folds : seconds t ok q X A B x xs = xs.foldr (fun p ys => p.2 :: ys) [] := by
    rcases ok with rfl | rfl <;> lem_rfl
  rw [folds]
  clear folds
  induction xs <;> simp_all

end Basic

namespace Pats3
open Logical.Pats3 Logical.Proofs.Rows

variable (A B : HOL.Pointed)

theorem both_iff (p : A.carrier × B.carrier → A.carrier → B.carrier → Bool)
    (xs : List (A.carrier × B.carrier)) :
    both t ok A B p xs = true ↔ ∀ y ∈ xs, ∀ z ∈ xs, p y z.1 z.2 = true := by
  have eq : both t ok A B p xs = allList (fun y => allList (fun z => p y z.1 z.2) xs) xs := by
    rcases ok with rfl | rfl <;> lem_rfl
  simp only [eq, allList_spec]

theorem first_iff (p : A.carrier × B.carrier → A.carrier → Bool)
    (xs : List (A.carrier × B.carrier)) :
    first t ok A B p xs = true ↔ ∀ y ∈ xs, ∀ z ∈ xs, p y z.1 = true := by
  have eq : first t ok A B p xs = allList (fun y => allList (fun z => p y z.1) xs) xs := by
    rcases ok with rfl | rfl <;> lem_rfl
  simp only [eq, allList_spec]

end Pats3
end Silmaril.Logic.Lem.Sugar.Standard.Logical.Proofs
