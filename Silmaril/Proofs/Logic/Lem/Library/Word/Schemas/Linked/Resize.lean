module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Resize
public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Integers
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Lists
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Sequences

/-! # Resizing all raw inputs and identifying the entire function table -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

open Datatype.Adapter (anchor Schema scheme)
variable (s : Representation.Shapes (D d)) (C : Ctors d s) (e : Exports (world d))

theorem take_eq (r : rev d) : (take d r).closed = List.take := by
  let f := fun (b : Bool) (xs : Bs) (g : Bs → Nat → Bs → Bs × Bs) (ys : Bs) (n : Nat) (zs : Bs) =>
    if decide (n ≤ 0) then (ys.reverse, zs) else g (b :: ys) (n - 1) xs
  let z := fun (ys : Bs) (_ : Nat) (_ : Bs) => (ys.reverse, ([] : Bs))
  have hr (ys : Bs) (n : Nat) (xs : Bs) : (recOn f z xs ys n xs).1 = ys.reverse ++ xs.take n := by
    induction xs generalizing n ys with
    | nil => change ys.reverse = _; simp
    | cons b xs ih =>
      rw [recur]
      change (if decide (n ≤ 0) then (ys.reverse, b :: xs) else recOn f z xs (b :: ys) (n - 1) xs).1 = _
      cases n <;> simp [ih]
  exact funext fun n => funext fun xs => hr [] n xs

theorem append_eq : (append d).closed = (fun (xs ys : Bs) => xs ++ ys) := by
  let f := fun (b : Bool) (xs : Bs) (g : Bs → Bs → Bs) (_ ys : Bs) => b :: g xs ys
  let z := fun (_ ys : Bs) => ys
  have hr (xs ys : Bs) : recOn f z xs xs ys = xs ++ ys := by
    induction xs with
    | nil => rfl
    | cons b xs ih => rw [recur]; exact congrArg (b :: ·) ih
  exact funext fun xs => funext fun ys => hr xs ys

theorem clean_eq (r : rev d) (w : While d) (k : Take d) : (clean d s C r w k).closed = cleanV d s := by
  funext x
  obtain ⟨y, rfl⟩ := s.iso.surjective x
  let p := payload d s (s.iso y)
  let row := fun (l : val d (opt .nat)) (v : Bool) (ys : Bs) =>
    makeV d s l v (ys.reverse.dropWhile (fun b => if v then b else if b then false else true)).reverse
  change optionCaseV d s .nat p.1 (row p.1 p.2.1 p.2.2)
    (fun (n : Nat) => row p.1 p.2.1 (p.2.2.take (n - 1))) = _
  have be (v : Bool) : (fun (b : Bool) => if v then b else if b then false else true) = (· == v) := by
    funext b; cases b <;> cases v <;> rfl
  unfold p cleanV
  erw [pull_iso, optionCase_eq, Equiv.symm_apply_apply]
  unfold row makeV
  simp only [be]; erw [Equiv.symm_apply_apply]
  cases y with | mk l b xs => cases l <;> rfl

theorem shorter_eq (x y : Option Nat) :
    shorterV d s (option d s .nat x) (option d s .nat y) = option d s .nat (short x y) := by
  unfold shorterV testF itemF
  dsimp only
  erw [tag, tag, tag, tag]
  cases x with
  | none => rfl
  | some n =>
    erw [get]
    cases y with
    | none => rfl
    | some k =>
      erw [get]
      change (if decide (n < k) then option d s .nat (some n) else option d s .nat none) =
        option d s .nat (if decide (k ≤ n) then none else some n)
      by_cases h : n < k <;> simp [h, ← not_lt]

theorem tail_eq (n : Nat) (y : BitSeq) :
    resizeTail d s (option d s .nat (some n)) (option d s .nat y.len) y.sign y.low n =
      s.iso (let bs := (y.low ++ [y.sign]).take n
             match bs.getLast? with
             | none => y
             | some v => BitSeq.clean ⟨some n, v, bs.dropLast⟩) := by
  unfold resizeTail destImpl
  erw [optionCase_eq]
  unfold dest0 cleanV makeV
  dsimp only
  generalize (y.low ++ [y.sign]).take n = bs
  cases bs.getLast? <;> simp [Option.elim] <;> first | rfl | erw [Equiv.symm_apply_apply]

theorem resize_row (r : Clean d s) (k : Take d) (ap : Append d) (ds : Dest d s) :
    (resize d s C r k ap ds).closed = row d s := rfl

theorem row_eq : row d s = sizeV d s := by
  funext n x
  obtain ⟨l, rfl⟩ := (option d s .nat).surjective n
  obtain ⟨y, rfl⟩ := s.iso.surjective x
  unfold row rowBody cleanV sizeV
  dsimp only
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, pull_iso, shorter_eq, optionCase_eq]
  unfold makeV BitSeq.resize short
  erw [Equiv.symm_apply_apply]
  cases l with
  | none => rfl
  | some n =>
    change Nat at n
    dsimp only [Option.bind]
    by_cases h : y.clean.len.any (· ≤ n)
    · simp [h]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact tail_eq d s n y.clean

theorem resize_eq (r : Clean d s) (k : Take d) (ap : Append d) (ds : Dest d s) :
    (resize d s C r k ap ds).closed = sizeV d s :=
  (resize_row d s C r k ap ds).trans (row_eq d s)

theorem decode_eq (r : Read d) (cl : Clean d s) :
    (decode d s r cl).closed = decodeV d s := by
  funext x
  change native.read (payload d s (s.iso (s.iso.symm x).clean)).2 = _
  erw [pull_iso]; rfl

theorem encode_eq (w : Write d) (rs : Resize d s) :
    (encode d s C w rs).closed = encodeV d s := by
  change (fun (l : val d (opt .nat)) (i : Int) =>
    sizeV d s l (makeV d s (option d s .nat none) (native.write i).1 (native.write i).2)) = _
  funext l i
  unfold sizeV makeV
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases i <;> rfl

theorem identify (l : Lists d e) (q : Integers d e) (p : Packing d s e)
    (a : (fns d e).pad = toList d s)
    (r : (fns d e).decode = decodeV d s) (w : (fns d e).encode = encodeV d s) :
    readback e (carriers d) s = native := by
  change coordinates s (fns d e) = _
  unfold coordinates
  dsimp only
  erw [a, p.pack, q.read, q.write, r, w, l.length, p.null, l.reverse, l.skip, p.empty, p.nothing]
  unfold native
  congr 1
  · funext n x; unfold toList; erw [Equiv.symm_apply_apply]
  · funext xs
    let o := s.iso.optionCongr.trans (option d s seq)
    exact o.symm_apply_apply _
  · funext x; unfold decodeV; erw [Equiv.symm_apply_apply]
  · funext n i; unfold encodeV
    change s.iso.symm (s.iso (BitSeq.fromInteger ((option d s .nat).symm (option d s .nat n)) i)) = _
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · funext m
    change ((option d s seq).symm (option d s seq (m.map s.iso))).isNone = _
    erw [Equiv.symm_apply_apply]; cases m <;> rfl
  · exact (option d s .nat).symm_apply_apply _

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
