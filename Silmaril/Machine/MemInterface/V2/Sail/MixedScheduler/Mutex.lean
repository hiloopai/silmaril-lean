module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Protection
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Mutex

/-! # Race freedom from an ordinary mutex discipline
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {Q : Type} {P : Control.Program (Protocol.extended Nat) Nat Q}
  {lock : Nat → Nat} {w v : Protocol.World Nat} {a : Action Nat}
  {q r : Q × Protocol.World Nat} {es : List (Action Nat)} {inv : Q × Protocol.World Nat → Prop}

/-- Use the actual protocol world to discharge the permission condition of `prepend`. -/
theorem mutex_transfer (ok : protectedBy lock w a) (go : Ready w a v) :
    Transfer (ownerRights lock w) a (ownerRights lock v) :=
  Proofs.mutex_transfer ok go

/-- Every schedule follows the mutex ownership map, including tentative offers. -/
theorem mutex_permissions (disc : LockDiscipline P lock inv) (start : inv q)
    (sched : Visible.Runs (Protocol.schedule P) q es r) :
    Execution Transfer (ownerRights lock q.2) es (ownerRights lock r.2) :=
  Proofs.mutex_permissions disc start sched

/-- Neither monitor can race, independently of memory feasibility. -/
theorem mutex_no_fault {S : Type} (disc : LockDiscipline P lock inv) (start : inv q)
    (step : S → Action Nat → S → Prop) (p : Policy) (m : S) :
    ¬ Fault (Protocol.schedule P) id p step q m :=
  Proofs.mutex_no_fault disc start step p m

/-- Synchronized RA agrees with SC for this ordinary Sail client. -/
theorem mutex_ra_iff (disc : LockDiscipline P lock inv) (start : inv q) {u z : Mem} :
    Protocol.RARuns P q r u es z ↔
      Visible.Runs (Protocol.schedule P) q es r ∧ Execution Protocol.step u es z :=
  Proofs.mutex_ra_iff disc start

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
