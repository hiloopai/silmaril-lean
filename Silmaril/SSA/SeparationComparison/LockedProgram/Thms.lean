module

public import Silmaril.SSA.RAModelBridge.Spin.Thms
import Silmaril.Proofs.SSA.SeparationComparison.LockedProgram

/-! Precise return values for Neel Krishnaswami's allocating, locking
fork/join program `Std.prog2`. New transport of MemoryDialects schedules.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom RAModelBridge

variable {root : ℕ} {g : Heap ℕ} {x : Val ℕ} {B : Finset ℕ}

/-- Every terminating lock-table run, also beside a frame, returns zero or one. -/
theorem lock_returns {d : Config ℕ (Val ℕ)}
    (ex : Exits root (start root (Std.prog2.den PUnit.unit) g) B x d) :
    x = .num 0 ∨ x = .num 1 :=
  Proofs.lock_returns ex

/-- Both values occur on the empty heap with all live storage reclaimed. -/
theorem lock_values (root : ℕ) (x : Val ℕ) :
    (∃ B d, Exits root (start root (Std.prog2.den PUnit.unit) Heap.empty) B x d ∧
      d.mem.heap = Heap.empty) ↔ x = .num 0 ∨ x = .num 1 :=
  Proofs.lock_values root x

/-- The same upper bound holds with private CAS words. -/
theorem spin_returns {d : Spin.State ℕ (Val ℕ)}
    (ex : Spin.Exits root (Spin.encode (start root (Std.prog2.den PUnit.unit) g)) B x d) :
    x = .num 0 ∨ x = .num 1 :=
  Proofs.spin_returns ex

/-- Both values remain attainable with CAS retries and an empty live final heap. -/
theorem spin_values (root : ℕ) (x : Val ℕ) :
    (∃ B d, Spin.Exits root (Spin.encode (start root (Std.prog2.den PUnit.unit) Heap.empty)) B x d ∧
      d.mem.heap = Heap.empty) ↔ x = .num 0 ∨ x = .num 1 :=
  Proofs.spin_values root x

end SSA.SeparationComparison
