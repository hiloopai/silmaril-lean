module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.AndElim

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim

theorem evalAll_eq (v : SE → Bool) (xs : List SE) : evalAll v xs = xs.all (eval v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalAll, ih]

theorem operand_sound {v : SE → Bool} {xs : List SE} {i : Nat} {t : SE}
    (h : eval v (conjunction xs) = true) (atOperand : xs[i]? = some t) : eval v t = true := by
  change evalAll v xs = true at h
  rw [evalAll_eq] at h
  exact List.all_eq_true.mp h t (List.mem_of_getElem? atOperand)

theorem edge_sound {p : LinkedPacket} {a : Asserted.Projection} {e : Edge} {v : SE → Bool}
    (h : Asserted.check p a = true) (link : Linked p a e) (inputs : Asserted.InputsTrue p (eval v)) :
    ∃ t, Asserted.boolTerm p e.conclusion = some t ∧ eval v t = true := by
  obtain ⟨term, ht, hv⟩ := Asserted.check_sound h inputs link.leaf link.member
  rw [link.parentTerm] at ht
  cases ht
  exact ⟨link.child, link.childTerm, operand_sound hv link.atOperand⟩

theorem validate_sound {dag asserted edge : ByteArray} (h : AndElim.validate dag asserted edge = true) :
    ∃ p a e, decodeLinked true dag = some p ∧ Asserted.decode asserted = some a ∧ AndElim.decode edge = some e ∧
      ∀ v, Asserted.InputsTrue p (eval v) → ∃ t, Asserted.boolTerm p e.conclusion = some t ∧ eval v t = true := by
  cases hp : decodeLinked true dag with
  | none => simp [AndElim.validate, hp] at h
  | some p =>
    cases ha : Asserted.decode asserted with
    | none => simp [AndElim.validate, hp, ha] at h
    | some a =>
      cases he : AndElim.decode edge with
      | none => simp [AndElim.validate, hp, ha, he] at h
      | some e =>
        cases hl : link p a e with
        | none => simp [AndElim.validate, hp, ha, he, hl] at h
        | some l =>
          exact ⟨p, a, e, rfl, rfl, rfl, fun _ => edge_sound (by simpa [AndElim.validate, hp, ha, he, hl] using h) l⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.AndElim
