module

public import Silmaril.SSA.SchedulerRecords.Observable.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
public import Silmaril.SSA.WitnessCuts.Clients.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.SchedulerRecords.Semantic

/-! # Record equations with arbitrarily many observable choices

Independent work on Neel Krishnaswami's *ssa-v2* base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

public section
namespace SSA.SchedulerRecords
open Ref SSA.Std ReturningRecords.Scheduler Nom
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

open BasePreservation.Escape RecordSaturation ReturningRecords
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {s t : Lbl sig Γ l k} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
open RuleCorrespondence WitnessCuts
local notation "H" => Der (baseSpecs N) (HeapTypicality.effects N)

/-- The router preserves the argument and heap and binds no name.
Each event comes from a real physical choice, even at a product entry. -/
theorem choice_events (p : Bool → RTm I Γ l (.lab k)) (γ : (model N).env Γ)
    (x : (model N).lab k) (w : Heap N) {o : Option (Res N ((model N).lab l × Heap N))} :
    o ∈ events (choose p) γ x w ↔ ∃ b, o ∈ events (p b) γ x w :=
  Proofs.choice_events p γ x w

/-- Transport every event of a valid equation on an admitted owned heap. -/
theorem events_eq {a b : RTm I Γ l (.lab k)} {γ : (model N).env Γ} {x : (model N).lab k}
    {w : Heap N} (e : EqLab L a b M) (h : w ∈ M.at γ x) : events a γ x w = events b γ x w :=
  Proofs.events_eq e h

/-- Recover equal outcomes at the same reply, even for nested calls. -/
theorem Separated.split {p q : Bool → Lbl sig Γ l k} (h : Separated M p q)
    (a : Proven (.lab .part L (realize I (scheduled p)) (M.set .none)))
    (d : Proven (.lab .part L (realize I (scheduled q)) (M.set .none)))
    (e : Bare M (scheduled p) (scheduled q)) (b : Bool) : Bare M (p b) (q b) :=
  Proofs.split_events h a d e b

namespace Observable

/-- Ordinary outcomes suffice if opposing branches are distinguishable.
There is no uniform-reply condition or test on intermediate cuts. -/
theorem bare_iff (ok : Observable M s t)
    (a : Proven (.lab .part L (realize I s) (M.set .none)))
    (d : Proven (.lab .part L (realize I t) (M.set .none))) :
    Proven (.eqLab L (realize I s) (realize I t) M) ↔ Bare M s t :=
  ⟨fun h => Proofs.unframed (Proofs.sound h), Proofs.reconstruct ok a d⟩

/-- Arbitrary cuts at either record, including comparisons using simulation. -/
theorem meet (ok : Observable (M.meet U) s t)
    (d : Proven (.eqLab L (realize I s) (realize I t) M))
    (h : Proven (.eqLab L (realize I s) (realize I t) U)) :
    Proven (.eqLab L (realize I s) (realize I t) (M.meet U)) :=
  Proofs.observable_meet ok d h

/-- Test the observable choices in the smaller context. -/
theorem ex (ok : Observable B.ex s t)
    (d : Proven (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    Proven (.eqLab L (realize I s) (realize I t) B.ex) :=
  Proofs.observable_ex ok d

/-- For nonallocating endpoints semantic validity also supplies both
syntactic typings. No typing hypotheses on an intermediate label. -/
theorem valid_iff (ok : Observable M s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t)) :
    Proven (.eqLab L (realize I s) (realize I t) M) ↔ EqLab L (realize I s) (realize I t) M :=
  ⟨Proofs.sound, Proofs.of_valid ok hs ht⟩

/-- The premises may use the fourteen typed heap schemas, including
commutation. Only the two original endpoints must omit allocation. -/
theorem meet_heap (ok : Observable (M.meet U) s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t))
    (d : H (.eqLab L (realize I s) (realize I t) M))
    (h : H (.eqLab L (realize I s) (realize I t) U)) :
    H (.eqLab L (realize I s) (realize I t) (M.meet U)) :=
  Proofs.heap_meet ok hs ht d h

/-- Hiding at the same heap table, with any witness sort. -/
theorem ex_heap (ok : Observable B.ex s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t))
    (d : H (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    H (.eqLab L (realize I s) (realize I t) B.ex) :=
  Proofs.heap_ex ok hs ht d

end Observable
end SSA.SchedulerRecords
