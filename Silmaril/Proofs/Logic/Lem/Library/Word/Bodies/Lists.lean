module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies
public import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies.Proofs
open scoped Shallow
open Library.Lists.Equations

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
variable (x : Bool) (xs ys : List Bool) (p : Bool → Bool) (n : Nat)

private theorem ra_nil : reverseAppend s t [] = (fun zs => zs) :=
  Eq.mp (by lem_rfl) ((reverseAppendLoop s t).valid [])
private theorem ra_cons : reverseAppend s t (x :: xs) = (fun zs => reverseAppend s t xs (x :: zs)) :=
  Eq.mp (by lem_rfl) ((reverseAppendLoop s t).valid (x :: xs))

private theorem reverse_code : reverse s t xs = reverseAppend s t xs [] := by lem_rfl

theorem reverse_value : reverse s t xs = xs.reverse := by
  rw [reverse_code]
  exact reverse_eq _ (congrFun (ra_nil ..)) (fun x xs => congrFun (ra_cons s t x xs)) xs

private theorem ap_nil : append s t [] = (fun zs => zs) :=
  Eq.mp (by lem_rfl) ((appendLoop s t).valid [])
private theorem ap_cons : append s t (x :: xs) = (fun zs => x :: append s t xs zs) :=
  Eq.mp (by lem_rfl) ((appendLoop s t).valid (x :: xs))

theorem append_value : append s t xs ys = xs ++ ys :=
  append_eq _ (congrFun (ap_nil ..)) (fun x xs => congrFun (ap_cons s t x xs)) xs ys

private theorem len_nil : length s t [] = (0 : Nat) :=
  Eq.mp (by lem_rfl) ((lengthLoop s t).valid [])
private theorem len_cons : length s t (x :: xs) = Nat.succ (length s t xs) :=
  Eq.mp (by lem_rfl) ((lengthLoop s t).valid (x :: xs))

theorem length_value : length s t xs = xs.length :=
  length_eq _ (len_nil ..) (len_cons s t) xs

private theorem tr_nil : ∀ a f, map_tr s t a f [] = reverse s t a :=
  Eq.mp (by lem_rfl) ((map_trLoop s t).valid [])
private theorem tr_cons : ∀ a f, map_tr s t a f (x :: xs) = map_tr s t (f x :: a) f xs :=
  Eq.mp (by lem_rfl) ((map_trLoop s t).valid (x :: xs))
private theorem count_nil : ∀ f, count_map s t f [] = (fun _ => []) :=
  Eq.mp (by lem_rfl) ((count_mapLoop s t).valid [])
private theorem count_cons : ∀ f, count_map s t f (x :: xs) =
    (fun (k : Nat) => f x :: if decide (k < 5000) then count_map s t f xs (k+1) else map_tr s t [] f xs) :=
  Eq.mp (by lem_rfl) ((count_mapLoop s t).valid (x :: xs))

private theorem map_code : map s t p xs = count_map s t p xs (0 : Nat) := by lem_rfl

theorem map_value : map s t p xs = xs.map p := by
  have steps : MapSteps p (fun a => map_tr s t a p) (count_map s t p) := {
    trNil a := (tr_nil s t a p).trans (reverse_value ..)
    trCons a x xs := tr_cons s t x xs a p
    nil i := congrFun (count_nil s t p) i
    cons x xs i := by simpa using congrFun (count_cons s t x xs p) i }
  rw [map_code]
  exact count_map_eq steps xs 0

private theorem reverseMap_code : reverseMap s t p xs = reverse s t (map s t p xs) := by lem_rfl

theorem reverseMap_value : reverseMap s t p xs = (xs.map p).reverse := by
  rw [reverseMap_code, map_value, reverse_value]

private theorem split_nil : ∀ a k, splitAtAcc s t a k [] = (reverse s t a, []) :=
  Eq.mp (by lem_rfl) ((splitAtAccLoop s t).valid [])
private theorem split_cons : ∀ a (k : Nat), splitAtAcc s t a k (x :: xs) =
    if decide (k ≤ 0) then (reverse s t a, x :: xs) else splitAtAcc s t (x :: a) (k-1) xs :=
  Eq.mp (by lem_rfl) ((splitAtAccLoop s t).valid (x :: xs))

private theorem splitAt_code : splitAt s t n xs = splitAtAcc s t [] n xs := by lem_rfl

private theorem split_value : splitAt s t n xs = (xs.take n, xs.drop n) := by
  have steps : SplitSteps (splitAtAcc s t) := {
    nil a n := by rw [split_nil, reverse_value]
    cons a n x xs := by rw [split_cons, reverse_value]; simp }
  rw [splitAt_code]
  exact splitAt_eq steps n xs

private theorem take_code : take s t n xs = (splitAt s t n xs).1 := by lem_rfl

theorem take_value : take s t n xs = xs.take n := by
  rw [take_code, split_value]

private theorem drop_code : drop s t n xs = (splitAt s t n xs).2 := by lem_rfl

theorem drop_value : drop s t n xs = xs.drop n := by
  rw [drop_code, split_value]

private theorem while_nil : ∀ p, splitWhile_tr s t p [] = (fun a => (reverse s t a, [])) :=
  Eq.mp (by lem_rfl) ((splitWhile_trLoop s t).valid [])
private theorem while_cons : ∀ (f : Bool → Bool), splitWhile_tr s t f (x :: xs) =
    (fun a => if f x then splitWhile_tr s t f xs (x :: a) else (reverse s t a, x :: xs)) :=
  Eq.mp (by lem_rfl) ((splitWhile_trLoop s t).valid (x :: xs))

private theorem while_value : (splitWhile_tr s t p xs ys).2 = xs.dropWhile p := by
  induction xs generalizing ys with
  | nil => rw [while_nil]; rfl
  | cons x xs ih =>
    rw [while_cons]
    cases h : p x <;> simp [List.dropWhile, h, ih]

private theorem dropWhile_code : dropWhile s t p xs = (splitWhile_tr s t p xs []).2 := by lem_rfl

theorem dropWhile_value : dropWhile s t p xs = xs.dropWhile p := by
  rw [dropWhile_code, while_value]

private theorem dest_nil : ∀ a b, dest_init_aux s t a b [] = (reverse s t a, b) :=
  Eq.mp (by lem_rfl) ((dest_init_auxLoop s t).valid [])
private theorem dest_cons : ∀ a b, dest_init_aux s t a b (x :: xs) = dest_init_aux s t (b :: a) x xs :=
  Eq.mp (by lem_rfl) ((dest_init_auxLoop s t).valid (x :: xs))

theorem dest_value (b : Bool) : dest_init_aux s t ys b xs =
    (ys.reverse ++ (b :: xs).dropLast, (b :: xs).getLast (by simp)) := by
  induction xs generalizing ys b with
  | nil => rw [dest_nil, reverse_value]; simp
  | cons x xs ih => rw [dest_cons, ih]; simp [List.append_assoc]

end Silmaril.Logic.Lem.Library.Word.Bodies.Dependencies.Proofs
