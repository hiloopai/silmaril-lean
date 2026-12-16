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

/-- At any reachable source read, the cell is mapped and contains zero or one. -/
theorem locking_read {i : Thr Nat} {a : Nat} {κ : Value → Code Value}
    (run : I.M.PoolReaches (St.init locking) h σ h')
    (read : σ.tree i = some (SSA.Tree.node ⟨.inl (.inl .read), a⟩ κ)) :
    h'.val a = some (.num 0) ∨ h'.val a = some (.num 1) :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_read run read

/-- Krishnaswami's source scheduler itself returns only these two numbers,
even beside an arbitrary heap. This strengthens the example's typed post. -/
theorem prog2_returns {B : Finset Nat} (ex : I.M.withSched.Exits (SSA.Std.run2 (𝔸 := Nat)) h B v h') :
    v = .num 0 ∨ v = .num 1 :=
  Proofs.SSA.MemoryDialects.Typed.Examples.prog2_returns ex

theorem locking_returns (log : Schedule (fun _ => false) (St.init locking) h es σ h')
    (obs : b.observe p (start h) es s) (done : σ.Done v) : v = .num 0 ∨ v = .num 1 :=
  prog2_returns ((locking_post log obs).exits v done)

/-- Exact set of values on complete runs of each dialect from the empty heap. -/
theorem locking_values (b : Base) (p : Option RacePolicy) (v : Value) :
    (∃ es σ h' s, Schedule (fun _ => false) (St.init locking) SSA.Heap.empty es σ h' ∧
      b.observe p (start SSA.Heap.empty) es s ∧ s.control.done ∧ σ.Done v) ↔
        v = .num 0 ∨ v = .num 1 :=
  Proofs.SSA.MemoryDialects.Typed.Examples.locking_values b p v

end Silmaril.SSA.MemoryDialects.Typed.Examples
