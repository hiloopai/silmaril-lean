module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

theorem row_sound {x y : Row} (h : rowCheck x y = true) (v : SE → Bool) :
    x.eval v = y.eval v := by
  cases x <;> cases y <;> simp [rowCheck, Row.eval] at h ⊢
  · rw [h]
  · exact h.1.any_eq

theorem ordered_sound {xs ys : List Row} (len : xs.length = ys.length)
    (h : (xs.zip ys).all (fun (x,y) => rowCheck x y) = true) (v : SE → Bool) :
    xs.all (Row.eval v) = ys.all (Row.eval v) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      simp only [List.all_cons, row_sound h.1 v, ih len h.2]

theorem check_sound {a b : Packet} (h : check a b = true) (v : SE → Bool) :
    a.eval v = b.eval v := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨_, ht⟩, la, lb⟩, hs⟩ := h
  simp only [Packet.eval, ordered_sound (la.trans lb.symm) hs v, ht]

theorem validate_sound {d e : ByteArray} (h : validate d e = true) (v : SE → Bool) :
    ∃ a b, decode false d = some a ∧ decode true e = some b ∧
      a.datatypes = b.datatypes ∧ a.tracker = b.tracker ∧ a.eval v = b.eval v := by
  cases hd : decode false d with
  | none => simp [validate, hd] at h
  | some a =>
    cases he : decode true e with
    | none => simp [validate, hd, he] at h
    | some b =>
      have hc : check a b = true := by simpa [validate, hd, he] using h
      refine ⟨a, b, rfl, rfl, ?_, ?_, check_sound hc v⟩ <;>
        simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      · exact hc.1.1.1
      · exact hc.1.1.2

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
