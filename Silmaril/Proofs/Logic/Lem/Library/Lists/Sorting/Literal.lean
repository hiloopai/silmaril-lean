module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Defs
import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
import all Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Defs

/-! # Recover the saved folds and discharge the nested pattern tests

The step uses the stored tail and its curried recursive answer. The
empty case of the inner match never compares against the type's point.
-/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Proofs
open Core Shallow
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 3000000

noncomputable section
variable (isa : Bool)

private def imp : Bool → Bool → Bool :=
  lem_at% (lem_export% (linked false).development ["Bool", "-->"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

private def con : Bool → Bool → Bool :=
  lem_at% (lem_export% (linked false).development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

private def insertionTable {α : Type} (xs : List α) :
    List α × ((α → α → Bool) → α → List α → List α) :=
  xs.foldr (fun x acc => (x :: acc.1, fun cmp e _ =>
    if cmp x e then x :: acc.2 cmp e acc.1 else e :: x :: acc.1)) ([], fun _ e _ => [e])

private theorem ins_table (δ : TyEnv 1) (cmp : (δ 0).carrier → (δ 0).carrier → Bool)
    (e : (δ 0).carrier) (xs : List (δ 0).carrier) :
    insert isa δ cmp e xs = (insertionTable xs).2 cmp e xs := by cases isa <;> lem_rfl

-- Tests emitted for the inner two-row match.
private def byTail {α : Type} (xs : List α) (step : Bool) :=
  if (if xs.isEmpty then true else false) then true
  else if (if !xs.isEmpty then true else false) then step else true

private def sortedTable {α : Type} (x0 : α) (xs : List α) :
    List α × ((α → α → Bool) → List α → Bool) :=
  xs.foldr (fun x acc => (x :: acc.1, fun cmp _ =>
    byTail acc.1 (con (cmp x (Pattern.Primitives.splitList x0 acc.1).1) (acc.2 cmp acc.1))))
    ([], fun _ _ => true)

private theorem sorted_table (δ : TyEnv 1) (cmp : (δ 0).carrier → (δ 0).carrier → Bool)
    (xs : List (δ 0).carrier) :
    sorted isa δ cmp xs = (sortedTable (δ 0).point xs).2 cmp xs := by cases isa <;> lem_rfl

private theorem con_eq (x y : Bool) : con x y = (x && y) := by
  cases x <;> cases y <;> lem_rfl

private theorem imp_eq (x y : Bool) : imp x y = (!x || y) := by
  cases x <;> cases y <;> lem_rfl

private theorem fst_ins {α : Type} (xs : List α) : (insertionTable xs).1 = xs := by
  induction xs <;> simp_all [insertionTable]

private theorem fst_sorted {α : Type} (x0 : α) (xs : List α) : (sortedTable x0 xs).1 = xs := by
  induction xs <;> simp_all [sortedTable]

variable (δ : TyEnv 1) (p : (δ 0).carrier → (δ 0).carrier → Bool)

attribute [local irreducible] linked insert sorted con imp

theorem insert_value : insert isa δ p = insertBy p := by
  apply insert_source
  · intro e
    rw [ins_table]
    rfl
  · intro e x xs
    rw [ins_table, ins_table]
    change (if p x e then x :: (insertionTable xs).2 p e (insertionTable xs).1
            else e :: x :: (insertionTable xs).1) = _
    rw [fst_ins]

theorem sorted_value : sorted isa δ p = isSortedBy p := by
  funext xs
  induction xs with
  | nil => rw [sorted_table]; rfl
  | cons x xs ih =>
    rw [sorted_table]
    let pt := (δ 0).point
    change byTail (sortedTable pt xs).1
      (con (p x (Pattern.Primitives.splitList pt (sortedTable pt xs).1).1)
        ((sortedTable pt xs).2 p (sortedTable pt xs).1)) = _
    rw [fst_sorted, ← sorted_table isa, ih, con_eq]
    cases xs <;> rfl

open Classical in
private def allB {α : Type} (f : α → Bool) := decide (∀ x, f x = true)

private theorem allB_iff {α : Type} {f : α → Bool} : allB f = true ↔ ∀ x, f x = true :=
  by simp [allB]

private def transB {α : Type} (cmp : α → α → Bool) :=
  allB fun x => allB fun y => allB fun z => imp (con (cmp x y) (cmp y z)) (cmp x z)

private def form : Bool :=
  allB fun xs => allB fun e => allB fun cmp =>
    imp (con (transB cmp) (sorted isa δ cmp xs)) (sorted isa δ cmp (insert isa δ cmp e xs))

private def matrix : Prop :=
  ∀ (env : TyEnv 1) (_ : @Env 1 0 (linked isa).prepared.types env Fin.elim0), form isa env = true

private theorem view_eq : originHolds (obligation isa).claim = matrix isa := by
  cases isa <;> lem_rfl

private theorem impl (x y z : Bool) : imp (con x y) z = true ↔ (x = true → y = true → z = true) := by
  rw [imp_eq, con_eq]
  cases x <;> cases y <;> cases z <;> decide

private theorem trans_iff : transB p = true ↔ IsTrans _ (R p) := by
  simp only [transB, allB_iff, impl]
  exact ⟨fun h => ⟨h⟩, fun h => h.trans⟩

theorem obligation_iff : (obligation isa).Holds ↔
    ∀ (env : TyEnv 1) (cmp : (env 0).carrier → (env 0).carrier → Bool), IsTrans _ (R cmp) →
      ∀ e xs, isSortedBy cmp xs = true → isSortedBy cmp (insertBy cmp e xs) = true := by
  rw [NamedObligation.Holds, holds_origin, view_eq]
  simp only [matrix, form, allB_iff, impl, sorted_value, insert_value]
  constructor
  · intro h env cmp ht e xs
    exact h env (fun i => Fin.elim0 i) xs e cmp ((trans_iff env cmp).mpr ht)
  · intro h env _ xs e cmp ht
    exact h env cmp ((trans_iff env cmp).mp ht) e xs

private abbrev FoldStep (α : Type) := (List α → α → List α) → List α → List α → List α

private def foldTable {α : Type} (xs : List α) : List α × FoldStep α :=
  xs.foldr (fun x acc => (x :: acc.1, fun f b _ => acc.2 f (f b x) acc.1)) ([], fun _ b _ => b)

private theorem fold_table {α : Type} (xs : List α) (f : List α → α → List α) (b : List α) :
    (foldTable xs).2 f b xs = xs.foldl f b := by
  have fst : ∀ ys : List α, (foldTable ys).1 = ys := by
    intro ys; induction ys <;> simp_all [foldTable]
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (foldTable xs).2 f (f b x) (foldTable xs).1 = _
    rw [fst, ih, List.foldl_cons]

theorem alias_eq : (insertSortRef isa).apply δ = sort isa δ := by cases isa <;> lem_rfl

private theorem sort_table (xs : List (δ 0).carrier) :
    sort isa δ p xs = (foldTable xs).2 (fun l e => insert isa δ p e l) [] xs := by
  cases isa <;> lem_rfl

theorem sort_value : sort isa δ p = insertSortBy p := by
  funext xs
  rw [sort_table, fold_table, insert_value]
  rfl

theorem refuted : ¬ (obligation isa).Holds := by
  intro h
  let bit : TyEnv 1 := fun _ => ⟨Bool, false⟩
  let cmp : Bool → Bool → Bool := fun _ _ => false
  have tr : IsTrans Bool (R cmp) := ⟨fun _ _ _ h _ => h⟩
  have bad := (obligation_iff isa).mp h bit cmp tr true [false] rfl
  change isSortedBy cmp (insertBy cmp true [false]) = true at bad
  simp [insert_cons, cmp, isSortedBy] at bad

end
end Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Proofs
