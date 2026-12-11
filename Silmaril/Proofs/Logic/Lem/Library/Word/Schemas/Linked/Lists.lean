module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Integers

/-! # Induction on the list spine and the signed digit computation -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

theorem roll_fst {A} (f : Bool → Bs → A → A) (z : A) (xs : Bs) : (roll f z xs).1 = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (b :: ·) ih

theorem recur {A} (f : Bool → Bs → A → A) (z : A) (b xs) :
    recOn f z (b :: xs) = f b xs (recOn f z xs) := by
  change f b (roll f z xs).1 (recOn f z xs) = _
  rw [roll_fst]

theorem length_eq : (length d).closed = List.length := by
  let f := fun (_ : Bool) (xs : Bs) (g : Bs → Nat) (_ : Bs) => g xs + 1
  let z := fun _ : Bs => 0
  change (fun xs : Bs => recOn f z xs xs) = List.length
  funext xs
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [recur]; exact congrArg (· + 1) ih

theorem reverse_eq : (reverse d).closed = List.reverse := by
  let f := fun (b : Bool) (xs : Bs) (g : Bs → Bs → Bs) (_ ys : Bs) => g xs (b :: ys)
  let z := fun (_ ys : Bs) => ys
  have hr (xs ys : Bs) : recOn f z xs xs ys = xs.reverse ++ ys := by
    induction xs generalizing ys with
    | nil => rfl
    | cons b xs ih =>
      rw [recur]; change recOn f z xs xs (b :: ys) = _
      simp [ih]
  exact funext fun xs => (hr xs []).trans (List.append_nil _)

theorem skip_eq (r : rev d) : (skip d r).closed = List.dropWhile := by
  let f := fun b xs (g : Fn → Bs → Bs → Bs × Bs) (p : Fn) (_ ys : Bs) =>
    if p b then g p xs (b :: ys) else (ys.reverse, b :: xs)
  let z := fun (_ : Fn) (_ ys : Bs) => (ys.reverse, ([] : Bs))
  have hr (p : Fn) (xs ys : Bs) : (recOn f z xs p xs ys).2 = xs.dropWhile p := by
    induction xs generalizing ys with
    | nil => rfl
    | cons b xs ih =>
      rw [recur]
      simp only [f, List.dropWhile_cons]
      split <;> first | exact ih _ | rfl
  exact funext fun p => funext fun xs => hr p xs []

theorem mapTail_eq (r : rev d) : (mapTail d r).closed =
    (fun (ys : Bs) (p : Fn) (xs : Bs) => ys.reverse ++ xs.map p) := by
  let f := fun b xs (g : Bs → Fn → Bs → Bs) ys (p : Fn) (_ : Bs) => g (p b :: ys) p xs
  let z := fun (ys : Bs) (_ : Fn) (_ : Bs) => ys.reverse
  have hr (ys : Bs) (p : Fn) (xs : Bs) : recOn f z xs ys p xs = ys.reverse ++ xs.map p := by
    induction xs generalizing ys with
    | nil => exact (List.append_nil _).symm
    | cons b xs ih => rw [recur]; simp [f, ih]
  exact funext fun ys => funext fun p => funext fun xs => hr ys p xs

theorem mapped_eq (tr : tail d) : (mapped d tr).closed = List.map := by
  let f := fun b xs (g : Fn → Bs → Nat → Bs) (p : Fn) (_ : Bs) (i : Nat) =>
    p b :: (if decide (i < 5000) then g p xs (i + 1) else xs.map p)
  let z := fun (_ : Fn) (_ : Bs) (_ : Nat) => ([] : Bs)
  have hr (p : Fn) (xs : Bs) (i : Nat) : recOn f z xs p xs i = xs.map p := by
    induction xs generalizing i with
    | nil => rfl
    | cons b xs ih => rw [recur]; simp only [f, ih, ite_self, List.map_cons]
  exact funext fun p => funext fun xs => hr p xs 0

theorem accumulator_eq : (accumulator d).closed = acc := by
  let A := Int → Bs → Int
  let f := fun (b : Bool) (xs : Bs) (g : A) =>
    let plus := fun (i : Int) (_ : Bs) => g (i * 2 + 1) xs
    if decide (b = true) then plus else
    if decide (b = false) then (fun (i : Int) (_ : Bs) => g (i * 2) xs) else plus
  let z := fun (i : Int) (_ : Bs) => i
  have eq (i : Int) (xs : Bs) : recOn f z xs i xs = acc i xs := by
    induction xs generalizing i with
    | nil => rfl
    | cons b xs ih => rw [recur]; cases b <;> simpa [f, acc] using ih _
  exact funext fun i => funext fun xs => eq i xs

theorem not_eq : (fun (x : Bool) => if x then false else true) = Bool.not :=
  funext fun x => by cases x <;> rfl

theorem reading_eq (a : Known d accTy acc) (m : mapper d) (r : rev d) :
    (reading d a m r).closed = native.read := by
  change (fun p : Bool × Bs => if p.1 then -(BitSeq.unsigned (p.2.map (fun x => if x then false else true)) + 1)
    else BitSeq.unsigned p.2) = _
  rw [not_eq]; rfl

theorem digit_fixed (e : Exports (world d)) (r : rev d) (q : Known d bin Nat.div) (p : Known d bin Nat.mod) :
    (digitsStep d e r q p).closed digitFn = digitFn := by
  change (fun (xs : Bs) (n : Nat) => if decide (n > 0) then digitFn (decide (n % 2 = 1) :: xs) (n / 2) else xs.reverse) = digitFn
  funext xs n
  rw [show digitFn xs n = xs.reverse ++ (if n = 0 then [] else (n % 2 == 1)::BitSeq.digits (n / 2)) by rw [digitFn, BitSeq.digits]]
  by_cases h : n = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h, digitFn, beq_eq_decide]

theorem writing_eq (u : Known d dig digitFn) (v : Known d (int.arr natural) Int.natAbs) (m : mapper d) :
    (writing d u v m).closed = native.write := by
  change (fun i : Int => if decide (i < 0) then (true, (BitSeq.digits (-(i + 1)).natAbs).map (fun b => if b then false else true))
    else (false, BitSeq.digits i.natAbs)) = _
  rw [not_eq]
  funext i
  cases i with
  | ofNat n => simp [native, BitSeq.infinite]
  | negSucc n =>
    have e : -(Int.negSucc n + 1) = (n : Int) := by omega
    simp [e, native, BitSeq.infinite]

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
