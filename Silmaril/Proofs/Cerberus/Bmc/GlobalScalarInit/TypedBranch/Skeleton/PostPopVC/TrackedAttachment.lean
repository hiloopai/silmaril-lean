module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TrackedAttachment

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped
open Silmaril.Logic.Smt (SE)
open Bounds.Realization.Lower (ambient)
open Parent1281.Native Parent1281.Native.Tracked

private theorem fixed_mem {rows : List TypedOr.Row} {i : Nat} {t : SE}
    (h : fixedAt rows i = some t) : .fixed t ∈ rows := by
  unfold fixedAt at h
  cases e : rows[i]? with
  | none => simp [e] at h
  | some row =>
    cases row with
    | disj ts => simp [e] at h
    | fixed term =>
      have ht : term = t := by simpa [e] using h
      exact List.mem_of_getElem? (ht ▸ e)

private theorem key_ne {x y : SE} {s t : SE} {xs ys : List SE} (h : x ≠ y) :
    SE.list [s,x,.list xs] ≠ SE.list [t,y,.list ys] := by
  intro e
  exact h (by injection e with ls; injection ls with _ ls; injection ls)

private theorem first_not_wrapper (n : String) (items : List SE) :
    firstTerm ≠ Bounds.wrapper n items :=
  key_ne (by decide)

private theorem second_not_wrapper (n : String) (items : List SE) :
    secondTerm ≠ Bounds.wrapper n items :=
  key_ne (by decide)

private theorem tracker_not_wrapper (n : String) (items : List SE) :
    trackerTerm ≠ Bounds.wrapper n items :=
  key_ne (by decide)

theorem conditions {r : Result} {q : Parent1281.Linked r} (a : Attachment q)
    (M : UModel (ambient r.packet)) (residual : SE → Bool) (h : Tracked.Holds a M residual) :
    M.Holds (elaborated172 a.bindings) ∧ M.Holds (elaborated173 a.bindings) ∧
    active a M = true ∧ a.slot.items.all (leaf a M residual) = false := by
  unfold Tracked.Holds Packet.eval at h
  rw [a.slot.queue, a.slot.trackerTerm, a.trackerName, Bool.and_eq_true] at h
  have tr : active a M = true := by
    have ht : value a M residual trackerTerm = true := h.2
    simpa [value, leaf, tracker_not_wrapper, show trackerTerm ≠ firstTerm by decide,
      show trackerTerm ≠ secondTerm by decide] using ht
  have rows := List.all_eq_true.mp h.1
  have first := rows _ (List.mem_append_left _ (fixed_mem a.firstRow))
  have second := rows _ (List.mem_append_left _ (fixed_mem a.secondRow))
  have wrapper := rows (.fixed (Bounds.wrapper trackerName a.slot.items)) (by simp)
  refine ⟨?_,?_,tr,?_⟩
  · simpa [Logic.Smt.Uflia.Model.Holds, TypedOr.Row.eval, value, leaf, first_not_wrapper] using first
  · simpa [Logic.Smt.Uflia.Model.Holds, TypedOr.Row.eval, value, leaf, second_not_wrapper,
      show secondTerm ≠ firstTerm by decide] using second
  · simpa [TypedOr.Row.eval, value, a.trackerName,tr] using wrapper

theorem parent_from_query {dag asserted table : ByteArray} {r : Result}
    (checked : validate dag asserted table = some r) {q : Parent1281.Linked r} (a : Attachment q)
    (M : UModel (ambient r.packet)) (residual : SE → Bool) (h : Tracked.Holds a M residual)
    (d : Coherent (reduct a.bindings M)) (m : Replay.Model) :
    d.pointer (aliasValue (reduct a.bindings M)) ≠ .null := by
  obtain ⟨first,second,_,_⟩ := conditions a M residual h
  exact projected_nonnull checked a.bindings M d m first second

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TrackedAttachment
