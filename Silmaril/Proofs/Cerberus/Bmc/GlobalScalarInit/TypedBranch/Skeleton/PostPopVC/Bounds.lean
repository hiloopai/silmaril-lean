module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Defs

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Skeleton.PostPopVC.TypedOr Skeleton.PostPopVC.TypedOr.Bounds
open GuardBinding.Semantics (Valuation)

theorem term_eval (v : Valuation) (x : PNVI) (m : Replay.Model) (s : Side) (n : String)
    (h : quote (term s n) = some (s,n)) :
    Replay.eval (realize v x m) (term s n) ↔ predicate x s n := by
  have he : Replay.eval (realize v x m) (term s n) ↔ (realize v x m).atom (term s n) := by
    cases s <;> rfl
  have hn : Installed.scalarName boolSort (term s n) = none := by cases s <;> rfl
  rw [he]
  simp [realize,Reflected.realizeBool,hn,project,h]

theorem comparison_agrees {p : LinkedPacket} {s : Side} {i : Nat} (q : Linked p s i)
    (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Replay.Holds p.nodes (realize v x m) i ↔ predicate x s q.name := by
  simp [Replay.Holds,q.meaning,term_eval v x m s q.name q.quoted]

theorem comparison_bit {p : LinkedPacket} {s : Side} {i : Nat} (q : Linked p s i)
    (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Row.eval (Replay.Boolean.bits (realize v x m)) (.fixed (term s q.name)) = true ↔
      predicate x s q.name := by
  simpa [Row.eval,Replay.Boolean.bits] using term_eval v x m s q.name q.quoted

theorem installed_agrees {p : LinkedPacket} (b : Slot p) (v : Valuation) (x : PNVI) (m : Replay.Model) :
    Packet.eval (Replay.Boolean.bits (realize v x m)) p.packet = true ↔
      (b.priorRows.all (Row.eval (Replay.Boolean.bits (realize v x m))) = true ∧
       v.bool (Installed.smtName b.tracker.name) = true ∧ ¬ Replay.evalAll (realize v x m) b.items) := by
  let M := realize v x m
  have tr : Replay.eval M (Installed.scalar boolSort b.tracker.name) ↔
      v.bool (Installed.smtName b.tracker.name) = true := by
    have h := Reflected.tracker_agreement b.tracker v (project x m)
    simpa [Replay.Holds,b.tracker.exactRef,M,realize] using h
  have wrap : Replay.eval M (wrapper b.tracker.name b.items) ↔
      (Replay.eval M (Installed.scalar boolSort b.tracker.name) → ¬ Replay.evalAll M b.items) := Iff.rfl
  change Packet.eval (Replay.Boolean.bits M) p.packet = true ↔ _
  simp only [Packet.eval,b.queue,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,Row.eval,b.trackerTerm,Replay.Boolean.bits,decide_eq_true_eq,wrap,tr]
  tauto

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Bounds
