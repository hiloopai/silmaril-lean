module

public import Silmaril.Languages.Starlark.Lists.BinaryOrder.Defs
import Init.Data.UInt.Lemmas

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinaryOrder

open Silmaril.Languages.Starlark.Lists.BinaryOrder

private theorem byte_lt {x y : UInt8} (h : x.toNat < y.toNat) : compare x y = .lt := by
  change compareOfLessAndEq x y = .lt
  simp [compareOfLessAndEq, UInt8.lt_iff_toNat_lt.mpr h]

private theorem byte_gt {x y : UInt8} (h : y.toNat < x.toNat) : compare x y = .gt := by
  have notLt : ¬ x < y := fun lt => Nat.lt_asymm h (UInt8.lt_iff_toNat_lt.mp lt)
  have notEq : x ≠ y := fun eq => Nat.lt_irrefl _ (eq ▸ h)
  change compareOfLessAndEq x y = .gt
  simp [compareOfLessAndEq, notLt, notEq]

private theorem byte_eq (x : UInt8) : compare x x = .eq := by
  change compareOfLessAndEq x x = .eq
  simp [compareOfLessAndEq]

private theorem spec_exact {xs ys : List UInt8} {ord : Ordering} (h : Compares xs ys ord) :
    List.compareLex compare xs ys = ord := by
  induction h with
  | empty => exact List.compareLex_nil_nil
  | shorter => exact List.compareLex_nil_cons
  | longer => exact List.compareLex_cons_nil
  | lower h => simp [List.compareLex_cons_cons, byte_lt h]
  | higher h => simp [List.compareLex_cons_cons, byte_gt h]
  | same _ _ ih => simp [List.compareLex_cons_cons, ih]

private theorem spec_total (xs ys : List UInt8) : Compares xs ys (List.compareLex compare xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .empty
    | cons y ys => simpa only [List.compareLex_nil_cons] using Compares.shorter y ys
  | cons x xs ih => cases ys with
    | nil => simpa only [List.compareLex_cons_nil] using Compares.longer x xs
    | cons y ys =>
      rcases Nat.lt_trichotomy x.toNat y.toNat with lt | eq | gt
      · simpa [List.compareLex_cons_cons, byte_lt lt] using Compares.lower (xs := xs) (ys := ys) lt
      · have same := UInt8.toNat_inj.mp eq
        subst y
        simpa [List.compareLex_cons_cons, byte_eq] using Compares.same x (ih ys)
      · simpa [List.compareLex_cons_cons, byte_gt gt] using Compares.higher (xs := xs) (ys := ys) gt

theorem compares_iff (left right : Array UInt8) (ord : Ordering) :
    Compares left.toList right.toList ord ↔ compareBytes left right = ord := by
  rw [compareBytes, Array.compareLex_eq_compareLex_toList]
  exact ⟨spec_exact, fun eq => eq ▸ spec_total left.toList right.toList⟩

end Silmaril.Proofs.Languages.Starlark.Lists.BinaryOrder
