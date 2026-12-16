module

public import Silmaril.SSA.MemoryDialects.Typed.Examples.Defs
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Examples

/-! # Executions of Neel Krishnaswami's standard programs on every rung -/

public section
namespace Silmaril.SSA.MemoryDialects.Typed.Examples

open _root_.SSA _root_.SSA.Ref

theorem passing_guarded : Guarded true true passing :=
  Proofs.SSA.MemoryDialects.Typed.Examples.passing_guarded

theorem locking_guarded : Guarded false true locking :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_guarded

/-- Arbitrary initial heaps, fresh allocation, and every SC-feasible schedule. -/
theorem passing_drf (h : Store) : DRF (fun _ => false) (St.init passing) h (start h) :=
  Proofs.SSA.MemoryDialects.Typed.Examples.passing_drf h

theorem locking_drf (h : Store) : DRF (fun _ => false) (St.init locking) h (start h) :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_drf h

/-- The child receives the cell, updates it and returns ownership through join. -/
theorem passing_runs : ∃ a j, Witness passing (passingLog a j) 1 :=
  Proofs.SSA.MemoryDialects.Typed.Examples.passing_runs

/-- Main first returns zero. Child first returns one. Both schedules terminate. -/
theorem locking_runs (first : Bool) : ∃ a l j, Witness locking (lockingLog a l j first) first.toNat :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_runs first

variable {σ : State Value} {h h' : Store} {es : List (Event Slot)} {s : World Slot} {b : Base}
  {p : Option RacePolicy} {v : Value}

/-- Even the full-conflict completion cannot change the return value. -/
theorem passing_returns (log : Schedule (fun _ => false) (St.init passing) h es σ h')
    (obs : b.observe p (start h) es s) (done : σ.Done v) : v = .num 1 :=
  Proofs.SSA.MemoryDialects.Typed.Examples.passing_returns log obs done

/-- Transfer of the total-mode source post, including the caller's frame. -/
theorem locking_post (log : Schedule (fun _ => false) (St.init locking) h es σ h')
    (obs : b.observe p (start h) es s) :
    Guarantee (St.init locking) h h (Machine.plus (exitPostT SSA.Std.post2))
      (fun _ => false) es σ h' s :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_post log obs

/-- The flag is atomic but creates no happens-before edge for the ordinary data. -/
theorem cas_does_not_publish : (scObs flagStart).feasible flagLog ∧ Race .conflicts flagLog :=
  Proofs.SSA.MemoryDialects.Typed.Examples.cas_does_not_publish

end Silmaril.SSA.MemoryDialects.Typed.Examples
