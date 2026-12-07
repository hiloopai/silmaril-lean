module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Asserted

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr (LinkedPacket decodeLinked)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted

theorem leaf_sound {p : LinkedPacket} {l : Leaf} {v : SE → Bool}
    (h : checkLeaf p l = true) (inputs : InputsTrue p v) :
    ∃ t, boolTerm p l.conclusion = some t ∧ v t = true := by
  simp only [checkLeaf, Bool.and_eq_true, beq_iff_eq] at h
  cases ht : boolTerm p l.conclusion with
  | none => simp [ht] at h
  | some t => exact ⟨t, rfl, inputs l.source l.conclusion t h.1 ht⟩

theorem check_sound {p : LinkedPacket} {a : Projection} {v : SE → Bool}
    (h : check p a = true) (inputs : InputsTrue p v) (l : Leaf) (hl : l ∈ a.leaves) :
    ∃ t, boolTerm p l.conclusion = some t ∧ v t = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  exact leaf_sound (h.2 l hl).2 inputs

theorem validate_sound {wire projection : ByteArray} (h : validate wire projection = true) :
    ∃ p a, decodeLinked true wire = some p ∧ decode projection = some a ∧
      ∀ v, InputsTrue p v → ∀ l ∈ a.leaves, ∃ t, boolTerm p l.conclusion = some t ∧ v t = true := by
  cases hp : decodeLinked true wire with
  | none => simp [validate, hp] at h
  | some p =>
    cases ha : decode projection with
    | none => simp [validate, hp, ha] at h
    | some a =>
      exact ⟨p, a, rfl, rfl, fun _ => check_sound (by simpa [validate, hp, ha] using h)⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Asserted
