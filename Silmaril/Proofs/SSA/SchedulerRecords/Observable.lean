module

public import Silmaril.Proofs.SSA.SchedulerRecords.Events
public import Silmaril.Proofs.SSA.SchedulerRecords.Cancel
import Silmaril.SSA.RecordSaturation.Heap.Thms
import Silmaril.SSA.ReturningRecords.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

open BasePreservation.Escape RecordSaturation ReturningRecords
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {s t : Lbl sig Γ l k} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}

private theorem events_iff {a b : RTm I Γ l (.lab k)} {γ : (model N).env Γ} {x : (model N).lab k}
    {w : Heap N} (ha : ¬ (model N).M.Faults (a.den γ x) w) (hb : ¬ (model N).M.Faults (b.den γ x) w) :
    (model N).M.out (a.den γ x) w = (model N).M.out (b.den γ x) w ↔ events a γ x w = events b γ x w := by
  rw [Machine.out_eq_iff']
  constructor
  · intro e
    obtain ⟨ht, hd⟩ := e.2 ha
    ext o
    cases o with
    | none => exact hd
    | some y => exact ht y
  · intro e
    have h o : o ∈ events a γ x w ↔ o ∈ events b γ x w := by rw [e]
    exact ⟨iff_of_false ha hb, fun _ => ⟨fun y => h (some y), h none⟩⟩

theorem events_eq {a b : RTm I Γ l (.lab k)} {γ : (model N).env Γ} {x : (model N).lab k}
    {w : Heap N} (e : EqLab L a b M) (h : w ∈ M.at γ x) : events a γ x w = events b γ x w :=
  (events_iff ((validLab_none_iff.mp e.1) γ x w h _ w (SepAlg.join_emp w)).1
    ((validLab_none_iff.mp e.2.1) γ x w h _ w (SepAlg.join_emp w)).1).mp (e.2.2 γ x w h _ w (SepAlg.join_emp w))

private theorem safe {t : RTm I Γ l (.lab k)} (d : Proven (.lab .part L t (M.set .none)))
    {γ : (model N).env Γ} {x : (model N).lab k} {w : Heap N} (h : w ∈ M.at γ x) :
    ¬ (model N).M.Faults (t.den γ x) w :=
  ((validLab_none_iff.mp (sound d)) γ x w h _ w (SepAlg.join_emp w)).1

/-- Constrain the *matching* reply with disjointness between opposite replies.
Outcomes within either program need not be unique. -/
private theorem match_reply {X : Type} {P Q : Bool → Set X}
    (hd : ∀ b, Disjoint (P b) (Q (!b))) (e : ∀ o, (∃ b, o ∈ P b) ↔ ∃ b, o ∈ Q b) (b : Bool) :
    P b = Q b := by
  have agree {o} {i j} (a : o ∈ P i) (d : o ∈ Q j) : i = j := by
    by_contra ne
    have h : j = !i := by cases i <;> cases j <;> simp_all
    exact Set.disjoint_left.mp (hd i) a (h ▸ d)
  ext o
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (e o).mp ⟨b, h⟩
    rwa [agree h hc]
  · intro h
    obtain ⟨c, hc⟩ := (e o).mpr ⟨b, h⟩
    rwa [← agree hc h]

private theorem branch_typed {p : Bool → Lbl sig Γ l k}
    (a : Proven (.lab .part L (realize I (scheduled p)) (M.set .none))) (b : Bool) :
    Proven (.lab .part L (realize I (p b)) (M.set .none)) := by
  have t := branches (p := fun b => realize I (p b)) a b
  rwa [LTyR.set_set] at t

theorem split_events {p q : Bool → Lbl sig Γ l k} (h : Separated M p q)
    (a : Proven (.lab .part L (realize I (scheduled p)) (M.set .none)))
    (d : Proven (.lab .part L (realize I (scheduled q)) (M.set .none)))
    (e : Bare M (scheduled p) (scheduled q)) (b : Bool) : Bare M (p b) (q b) := by
  intro γ x w hw
  have same := (events_iff (safe a hw) (safe d hw)).mp (e γ x w hw)
  change events (choose (fun b => realize I (p b))) γ x w = events (choose (fun b => realize I (q b))) γ x w at same
  apply (events_iff (safe (branch_typed a b) hw) (safe (branch_typed d b) hw)).mpr
  refine match_reply (P := fun b => events (realize I (p b)) γ x w)
    (Q := fun b => events (realize I (q b)) γ x w) (fun c => h c γ x w hw) ?_ b
  intro o
  exact (choice_events (fun j => realize I (p j)) γ x w).symm.trans
    (same ▸ choice_events (fun j => realize I (q j)) γ x w)

theorem reconstruct (ok : Observable M s t)
    (a : Proven (.lab .part L (realize I s) (M.set .none)))
    (d : Proven (.lab .part L (realize I t) (M.set .none)))
    (e : Bare M s t) : Proven (.eqLab L (realize I s) (realize I t) M) := by
  induction ok with
  | same => exact a.reflLab.effEqLab rfl (LTyR.set_set ..)
  | straight u v => exact (bare_iff u v a d).mpr e
  | returning u v r =>
    rcases r with x | y
    · exact (label_iff u v x a d).mpr e
    · exact ((label_iff v u y d a).mpr (fun γ z w hw => (e γ z w hw).symm)).symmLab
  | @query p q h _ ih =>
    exact assemble (p := fun b => realize I (p b)) (q := fun b => realize I (q b))
      (fun b => ih b (branch_typed a b) (branch_typed d b) (split_events h a d e b))
  | rewrite u v _ ih =>
    have l := lift u a
    have r := lift v d
    have dx := (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) l).2
    have dy := (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) r).2
    apply l.transLab
    refine (ih dx dy ?_).transLab r.symmLab
    intro γ x w hw
    exact ((sound l).2.2 γ x w hw _ w (SepAlg.join_emp w)).symm.trans
      ((e γ x w hw).trans ((sound r).2.2 γ x w hw _ w (SepAlg.join_emp w)))

end SSA.SchedulerRecords.Proofs
