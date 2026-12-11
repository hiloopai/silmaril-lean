module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Sequences
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Lists

/-! # Padding and optional sequence construction on arbitrary inputs -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {m : Nat} {Γ : Ctx 0 m} {a b c : Ty 0}

open Datatype.Adapter (anchor Schema scheme)
variable (s : Representation.Shapes (D d)) (C : Ctors d s) (e : Exports (world d))

theorem pull_iso (x : BitSeq) : payload d s (s.iso x) = (option d s .nat x.len, x.sign, x.low) := by
  unfold payload Representation.Shapes.iso
  rw [Representation.equiv_ctor]
  change Datatype.Payload.encode _ _ (s.sequenceLaw.select anchor Fin.elim0 (0 : Fin 1) (0 : Fin 1) _) = _
  erw [s.sequenceLaw.select_make]; rfl

theorem tag (a : Ty 0) (c : Fin 2) (x : Option (val d a)) :
    s.maybeLaw.test anchor (params d a) 0 c (option d s a x) =
      decide ((if x.isSome then 1 else 0 : Fin 2) = c) := by
  cases x with
  | none =>
    change s.maybeLaw.test _ _ _ _ (s.maybeLaw.make anchor (params d a) 0 (0 : Fin 2) _) = _
    erw [s.maybeLaw.test_make]; rfl
  | some x =>
    change s.maybeLaw.test _ _ _ _ (s.maybeLaw.make anchor (params d a) 0 (1 : Fin 2) _) = _
    erw [s.maybeLaw.test_make]; rfl

theorem get (a : Ty 0) (x : val d a) :
    s.maybeLaw.select anchor (params d a) 0 (1 : Fin 2) (option d s a (some x)) (0 : Fin 1) = x := by
  change s.maybeLaw.select anchor (params d a) 0 (1 : Fin 2) (s.maybeLaw.make anchor (params d a) 0 (1 : Fin 2) (fun _ => x)) (0 : Fin 1) = x
  erw [s.maybeLaw.select_make]

theorem padding_eq (u : Repeat d) : (padding d e u).closed = fill := by
  let f := fun (b : Bool) (xs : Bs) (g : Bodies.Pad) (n : Nat) (v : Bool) (_ : Bs) =>
    if decide (n = 0) then [] else b :: g (n - 1) v xs
  let z := fun (n : Nat) (v : Bool) (_ : Bs) => if decide (n = 0) then [] else List.replicate n v
  have eq (n : Nat) (v : Bool) (xs : Bs) : recOn f z xs n v xs = fill n v xs := by
    induction xs generalizing n with
    | nil => change z n v [] = _; cases n <;> simp [z, fill, BitSeq.boolList]
    | cons b xs ih =>
      rw [recur]
      change (if decide (n = 0) then [] else b :: recOn f z xs (n - 1) v xs) = _
      rw [ih]; cases n <;> simp [fill, BitSeq.boolList]
  exact funext fun n => funext fun v => funext fun xs => eq n v xs

theorem padded_eq (u : Known d padTy fill) : (padded d s u).closed = toList d s := by
  funext n x
  obtain ⟨y, rfl⟩ := s.iso.surjective x
  change fill n (payload d s (s.iso y)).2.1 (payload d s (s.iso y)).2.2 = BitSeq.boolList n (s.iso.symm (s.iso y))
  rw [pull_iso, Equiv.symm_apply_apply]; rfl

theorem optionCase_eq {B : Type} (x : Option (val d a)) (n : B) (f : val d a → B) :
    optionCaseV d s a (option d s a x) n f = x.elim n f := by
  unfold optionCaseV testF itemF
  cases x <;> erw [tag, tag]
  · rfl
  · erw [get]; rfl

theorem initAux_eq (r : rev d) : (initAux d r).closed = initial := by
  let f := fun b xs (g : Bs → Bool → Bs → Bs × Bool) ys v (_ : Bs) => g (v :: ys) b xs
  let z := fun (ys : Bs) (v : Bool) (_ : Bs) => (ys.reverse, v)
  have hr (ys : Bs) (v : Bool) (xs : Bs) : recOn f z xs ys v xs = initial ys v xs := by
    induction xs generalizing ys v with
    | nil => change (ys.reverse, v) = _; simp [initial]
    | cons b xs ih => rw [recur]; simp [f, ih, initial]
  exact funext fun ys => funext fun v => funext fun xs => hr ys v xs

theorem dest_eq (q : Known d initTy initial) : (dest d s C q).closed = destImpl d s := by
  apply funext; intro xs
  cases xs with
  | nil => rfl
  | cons b xs =>
    change option d s parts (some (initial [] b xs)) = option d s parts (dest0 (b :: xs))
    exact congrArg _ (by simp [initial, dest0, List.getLast?_eq_some_getLast]; rfl)

theorem packed_eq (ds : Dest d s) (l : len d) : (packed d s C ds l).closed = packV d s := by
  change (fun xs : Bs => optionCaseV d s parts (destImpl d s xs) (option d s seq none)
    (fun p => option d s seq (some (makeV d s (option d s .nat (some xs.length)) p.2 p.1)))) = _
  funext xs
  unfold destImpl
  erw [optionCase_eq]
  unfold dest0 packV BitSeq.fromBoolList
  cases xs.getLast? <;> simp [makeV] <;> rfl

theorem absence_eq : (absence d s).closed = absenceV d s := by
  funext x
  obtain ⟨y, rfl⟩ := (option d s seq).surjective x
  change (if testF d s seq 1 (option d s seq y) then false else testF d s seq 0 (option d s seq y)) = _
  unfold testF absenceV
  erw [tag, tag, Equiv.symm_apply_apply]; cases y <;> rfl

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Proofs
