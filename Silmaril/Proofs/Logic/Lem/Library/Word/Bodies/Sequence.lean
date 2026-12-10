module

public import Silmaril.Logic.Lem.Library.Word.SequenceOps
public import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Rows
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.View
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Lists

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Compiled Dependencies.Proofs

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (x : BitSeq) (bs : List Bool)

theorem invert_eq : bitSeqNot s t (iso s x) = iso s x.complement := by
  rw [invert_code, ite_self]
  unfold invertRow; rw [read_iso]; dsimp only
  rw [map_value]
  exact make_iso s x.complement

private theorem trim_eq (b : Bool) (xs : List Bool) : trimRow s t b xs = BitSeq.trim b xs := by
  rw [trimRow, reverse_value, dropWhile_value, reverse_value]
  have e : (b == ·) = (fun c : Bool => c == b) := by funext c; cases b <;> cases c <;> rfl
  rw [e]; rfl

theorem clean_eq : cleanBitSeq s t (iso s x) = iso s x.clean := by
  rw [clean_code, ite_self]
  unfold cleanRow; rw [read_iso]; dsimp only
  obtain ⟨l,b,xs⟩ := x
  cases l with
  | none =>
    erw [test_eq, trim_eq]
    exact make_iso s (BitSeq.mk none b xs).clean
  | some n =>
    erw [test_eq, test_eq, get_eq, take_value, trim_eq, trim_eq]
    exact make_iso s (BitSeq.mk (some n) b xs).clean

theorem shift_eq (n : Nat) :
    bitSeqArithmeticShiftRight s t (iso s x) n = iso s (x.shiftArithmetic n) := by
  rw [shift_code, ite_self]
  unfold shiftRow; rw [clean_eq, read_iso]; dsimp only
  rw [drop_value]
  let y := { x with low := x.clean.low.drop n }
  exact (congrArg (cleanBitSeq s t) (make_iso s y)).trans (clean_eq s t y)

theorem dest_eq : Dependencies.dest_init s t bs =
    option s parts (bs.getLast?.map (fun b => (bs.dropLast, b))) := by
  cases bs with
  | nil => erw [dest_nil, nothing_eq]; rfl
  | cons b bs => erw [dest_cons, dest_value, just_eq]; simp [List.getLast?_eq_some_getLast]; rfl

theorem from_eq : bitSeqFromBoolList s t bs =
    option s seq ((BitSeq.fromBoolList bs).map (iso s)) := by
  rw [from_code]
  unfold fromRow BitSeq.fromBoolList; dsimp only
  rw [dest_eq]
  cases bs.getLast? with
  | none => erw [test_eq, nothing_eq]; rfl
  | some b =>
    erw [test_eq, test_eq, get_eq, just_eq, just_eq, length_value]
    exact congrArg (fun y => option s seq (some y)) (make_iso s ⟨some bs.length,b,bs.dropLast⟩)

private def shorter (l m : Option Nat) : Option Nat :=
  l.bind fun n => if m.any (· ≤ n) then none else some n

private theorem width_test (c : Fin 2) (l : Option Nat) :
    test s .nat c (option s .nat l) = decide ((if l.isSome then 1 else 0 : Fin 2) = c) :=
  test_eq s .nat c l

private theorem width_get (n : Nat) : get s .nat (option s .nat (some n)) = n := get_eq ..

private theorem shorten_eq (l m : Option Nat) :
    shorten s (option s .nat l) (option s .nat m) = option s .nat (shorter l m) := by
  unfold shorten; dsimp only
  simp only [width_test]
  cases l with
  | none => exact nothing_eq s .nat
  | some n =>
    cases m with
    | none => erw [width_get]; exact just_eq s .nat n
    | some k =>
      erw [width_get, width_get]
      change (if decide (n < k) then just s .nat n else nothing s .nat) =
        option s .nat (if decide (k ≤ n) then none else some n)
      by_cases h : n < k
      · simp only [h, Nat.not_le_of_gt h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact just_eq s .nat n
      · simp only [h, Nat.le_of_not_gt h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact nothing_eq s .nat

private def cut (l : Option Nat) (y : BitSeq) (n : Nat) : BitSeq :=
  let z := (y.low ++ [y.sign]).take n
  match z.getLast? with
  | none => y
  | some b => (BitSeq.mk l b z.dropLast).clean

private theorem tail_eq (l : Option Nat) (n : Nat) :
    resizeTail s t (option s .nat l) (option s .nat x.len) x.sign x.low n = iso s (cut l x n) := by
  unfold resizeTail cut
  rw [append_value, take_value, dest_eq]
  dsimp only
  cases ((x.low ++ [x.sign]).take n).getLast? with
  | none => erw [test_eq]; exact make_iso s x
  | some b =>
    erw [test_eq, test_eq, get_eq]
    let z := BitSeq.mk l b ((x.low ++ [x.sign]).take n).dropLast
    exact (congrArg (cleanBitSeq s t) (make_iso s z)).trans (clean_eq s t z)

private theorem resize_spec (l : Option Nat) :
    BitSeq.resize l x = (shorter l x.clean.len).elim {x.clean with len := l} (cut l x.clean) := by
  cases l with
  | none => rfl
  | some n => simp only [BitSeq.resize, shorter, Option.bind_some]; split <;> rfl

theorem resize_eq (l : Option Nat) :
    resizeBitSeq s t (option s .nat l) (iso s x) = iso s (BitSeq.resize l x) := by
  rw [resize_code, ite_self, resize_spec]
  unfold resizeRow; rw [clean_eq, read_iso]; dsimp only
  rw [shorten_eq]
  cases shorter l x.clean.len with
  | none => erw [test_eq]; exact make_iso s {x.clean with len := l}
  | some n => erw [test_eq, test_eq, get_eq]; exact tail_eq s t x.clean l n

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
