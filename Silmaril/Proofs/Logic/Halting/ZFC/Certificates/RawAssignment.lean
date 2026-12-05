module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Encodable

private def bounded (n : Nat) (value : Option Nat) : Bool :=
  value.all (fun i => decide (i < n))

private theorem decodeFin_eq (n i : Nat) :
    decode (α := Fin n) i = decodeName n i := by
  change (@decode _ (Encodable.ofEquiv _ Fin.equivSubtype) i) = _
  rw [decode_ofEquiv]
  change (decodeSubtype i).map Fin.equivSubtype.symm = _
  rw [decodeSubtype, decode_nat]
  by_cases h : i < n <;> simp [h, decodeName]

private theorem erasedIndex (n code : Nat) :
    (decode (α := Option (Fin n)) code).map (Option.map Fin.val) =
      (decode (α := Option Nat) code).filter (bounded n) := by
  cases code with
  | zero => rfl
  | succ i =>
    rw [show decode (α := Option Nat) (i + 1) = some (some i) from rfl]
    by_cases h : i < n <;> simp [decodeFin_eq, decodeName, h, bounded, Option.filter]

private theorem erase_cons {α β : Type} (f : α → β) (head : Option α) (tail : Option (List α)) :
    ((List.cons <$> head <*> tail).map (List.map f)) =
      (List.cons <$> head.map f <*> tail.map (List.map f)) := by
  cases head <;> cases tail <;> rfl

private theorem filter_cons {α : Type} (p : α → Bool) (head : Option α) (tail : Option (List α)) :
    (List.cons <$> head.filter p <*> tail.filter (fun xs => xs.all p)) =
      (List.cons <$> head <*> tail).filter (fun xs => xs.all p) := by
  cases head with
  | none => rfl
  | some x =>
    cases tail with
    | none =>
      cases h : p x <;> simp [Option.filter, h, Seq.seq]
    | some xs =>
      cases hp : p x <;> cases hs : xs.all p <;> simp [Option.filter, Seq.seq, hp, hs]

private theorem erasedList (n code : Nat) :
    (decode (α := List (Option (Fin n))) code).map (List.map (Option.map Fin.val)) =
      (decode (α := List (Option Nat)) code).filter (fun xs => xs.all (bounded n)) := by
  induction code using Nat.strongRecOn with
  | ind code ih =>
    cases code with
    | zero => simp [Option.filter]
    | succ fields =>
      have smaller := (Nat.unpair_right_le fields).trans_lt (Nat.lt_succ_self fields)
      rw [decode_list_succ, erase_cons, erasedIndex, ih _ smaller, filter_cons, decode_list_succ]

private theorem assignmentImages_vector {n k : Nat} (v : Vector (Option (Fin n)) k) :
    assignmentImages v.get = v.toList.map (Option.map Fin.val) := by
  apply List.ext_getElem (by simp [assignmentImages])
  intro i ha hb
  simp [assignmentImages, Vector.get]

theorem decodeRawAssignment_eq (scope count code : Nat) :
    decodeRawAssignment scope count code =
      (decodeAssignment scope count code).map (fun images => assignmentImages images.get) := by
  change (decode (α := List (Option Nat)) code).filter
    (fun xs => (xs.length == count) && xs.all (bounded scope)) = _
  have filters :
      (decode (α := List (Option Nat)) code).filter
        (fun xs => (xs.length == count) && xs.all (bounded scope)) =
      ((decode (α := List (Option Nat)) code).filter (fun xs => xs.all (bounded scope))).filter
        (fun xs => xs.length == count) := by
    simp [Option.filter_filter, Bool.and_comm]
  rw [filters, ← erasedList]
  cases read : decode (α := List (Option (Fin scope))) code with
  | none => simp [decodeAssignment, read]
  | some xs =>
    by_cases h : xs.length = count <;>
      simp [decodeAssignment, read, h, Option.filter, assignmentImages_vector]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
