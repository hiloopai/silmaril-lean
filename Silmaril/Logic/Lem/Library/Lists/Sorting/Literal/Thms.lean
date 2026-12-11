module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Literal.Defs
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Sorting.Literal

/-! # Sorting on both Standard selections

The declarations and their printers are checked together. The unrestricted
claim is false in the linked runtime and in both induced target rooms.
-/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Literal
open Core Elaboration
attribute [local irreducible] linked

variable (isa : Bool) (δ : TyEnv 1) (p : (δ 0).carrier → (δ 0).carrier → Bool)

theorem linked_ok : Standard.linkSources (Extra.Literal.target isa) _ (some Standard.fullPredicates) =
    .ok (linked isa) := by unfold linked; exact sources.standardWith_ok _

theorem sorted_value : sorted isa δ p = isSortedBy p := Proofs.sorted_value isa δ p

theorem insert_value : insert isa δ p = insertBy p := Proofs.insert_value isa δ p

theorem alias_eq : (insertSortRef isa).apply δ = sort isa δ := Proofs.alias_eq isa δ

theorem sort_value : sort isa δ p = insertSortBy p := Proofs.sort_value isa δ p

/-- All four interpretations survive further checked installations. -/
theorem after {w : World} (e : Extension (linked isa).development.world w) :
    let M := @Model.reduct (linked isa).prepared.types _ _ e.hom
      (w.runtimeAt (e.types_eq.trans (linked isa).development.files.extension.types_eq))
    M sortedScheme (sortedRef isa).symbol δ p = isSortedBy p ∧
    M insertionScheme (insertionRef isa).symbol δ p = insertBy p ∧
    M sortScheme (insertSortRef isa).symbol δ p = insertSortBy p ∧
    M sortScheme (sortRef isa).symbol δ p = insertSortBy p := by
  erw [e.runtimeAt_reduct (D := (linked isa).prepared.types) (linked isa).development.files.extension.types_eq]
  exact ⟨sorted_value isa δ p, insert_value isa δ p,
    (congrFun (alias_eq isa δ) p).trans (sort_value isa δ p), sort_value isa δ p⟩

theorem hol_sorted (xs : List (δ 0).carrier) :
    sorted false δ p xs = true ↔ xs.IsChain (R p) := by
  rw [sorted_value]; exact sorted_hol p xs

theorem isabelle_sorted_iff :
    (∀ xs, sorted true δ p xs = true ↔ xs.Pairwise (R p)) ↔ IsTrans _ (R p) := by
  rw [sorted_value]; exact Sorting.trans_iff p

theorem ordered [Std.Total (R p)] [IsTrans _ (R p)] [Std.Antisymm (R p)] (xs : List (δ 0).carrier) :
    sort false δ p xs = qsort p xs ∧ sort true δ p xs = List.insertionSort (R p) xs := by
  rw [sort_value, sort_value]
  exact ⟨sort_hol p xs, sort_isa p xs⟩

theorem isabelle_insert [Std.Total (R p)] [Std.Antisymm (R p)]
    (x : (δ 0).carrier) (xs : List (δ 0).carrier) (h : xs.Pairwise (R p)) :
    insert true δ p x xs = List.orderedInsert (R p) x xs := by
  rw [insert_value]; exact insert_eq p x xs h

/-- A constant true comparison separates the linked sort from HOL4's
reversing quicksort even though the comparison is total and transitive. -/
theorem ties :
    let bit : TyEnv 1 := fun _ => ⟨Bool, false⟩
    let p := fun (_ _ : Bool) => true
    sort false bit p [false, true] ≠ qsort p [false, true] := by
  dsimp only
  rw [sort_value]
  exact qsort_ties

theorem perm (xs : List (δ 0).carrier) : (sort isa δ p xs).Perm xs := by
  rw [sort_value]; exact insertSort_perm p xs

/-- Recover every quantifier of the selected insertBy_1 at the named site. -/
theorem obligation_iff : (obligation isa).Holds ↔
    ∀ (env : TyEnv 1) (cmp : (env 0).carrier → (env 0).carrier → Bool), IsTrans _ (R cmp) →
      ∀ e xs, isSortedBy cmp xs = true → isSortedBy cmp (insertBy cmp e xs) = true :=
  Proofs.obligation_iff isa

/-- The empty relation on Bool is transitive. Inserting true into the sorted
singleton [false] produces two incomparable elements. -/
theorem refuted : ¬ (obligation isa).Holds := Proofs.refuted isa

/-- Later files preserve the same countermodel at the original declaration. -/
theorem refuted_after {w : World} (e : Extension (linked isa).development.world w) :
    ¬ ((obligation isa).claim.map e).sentence.holds (Development.runtime w) :=
  fun h => refuted isa ((Development.obligation_origin (obligation isa).claim).mpr
    ((Development.obligation_origin ((obligation isa).claim.map e)).mp h))

open Development in
theorem hol4_invalid (V : HOL4.FromLem.Family.Supply) :
    ¬ ((hol4 V).I.obj (adapted (linked isa).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (obligation isa).claim.sentence) :=
  fun h => refuted isa ((obligation_target_iff (obligation isa) ((toHOL4 V).ρ.app _)
    (hol4_expansive V _)).mpr h)

open Development in
theorem isabelle_invalid : ¬ (isabelle.I.obj (adapted (linked isa).development)).Entails ∅
    (ToIsabelle.translate (obligation isa).claim.sentence) :=
  fun h => refuted isa ((obligation_target_iff (obligation isa) (toIsabelle.ρ.app _)
    (isabelle_expansive _)).mpr h)

end Silmaril.Logic.Lem.Library.Lists.Sorting.Literal
