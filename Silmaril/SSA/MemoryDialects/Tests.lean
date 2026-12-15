module

import Silmaril.SSA.MemoryDialects.Thms

/-! Guards, forwarding, conflict classification, and synchronization direction. -/

namespace Silmaril.SSA.MemoryDialects
open Litmus

example : raceFree .conflicts [.cell 0 0 (.read 0), .cell 1 0 (.read 0)] := by decide

example : raceFree .conflicts [.cell 0 0 (.read 0), .cell 1 0 (.write 1)] = false := by decide

example : raceFree .conflicts [.cell 0 0 (.write 1), .sync 0 .fence, .sync 1 .fence,
    .cell 1 0 (.read 1)] = false := by decide

example : raceFree .conflicts [.cell 0 0 (.write 1), .sync 0 (.fork 1),
    .cell 1 0 (.read 1)] := by decide

example : raceFree .conflicts [.sync 0 (.fork 1), .cell 0 0 (.write 1),
    .cell 1 0 (.read 1)] = false := by decide

example : raceFree .conflicts [.cell 0 2 (.cas 0 1 true), .cell 1 2 (.cas 1 2 true)] := by decide

example : (pool.replay? [.cell 0 2 (.alloc 4), .cell 1 2 (.cas 0 5 false),
    .cell 0 2 (.cas 4 6 true)]).map (fun s => s.heap 2) = some (some 6) := rfl

example : pool.replay? [.cell 0 2 (.alloc 4), .cell 1 2 (.read 4)] = none := rfl
example : pool.replay? [.cell 0 4 (.write 7)] = none := rfl
example : pool.replay? [.cell 0 0 (.alloc 7)] = none := rfl
example : pool.control.step 0 (.join 1) = .wait := rfl
example : pool.replay? [.sync 0 (.detach 1), .sync 1 .finish, .sync 0 (.join 1)] = none := rfl

private def held := (pool.replay? [.sync 0 (.newLock 0), .sync 0 (.acquire 0)]).getD pool

example : held.control.step 1 (.acquire 0) = .wait := rfl
example : held.control.step 1 (.release 0) = .fault := rfl
example : held.control.step 0 (.destroy 0) = .fault := rfl

private def pending := ((held.embed.enqueue 0 0 4).enqueue 0 1 5).enqueue 0 0 6

example : pending.queue 0 = [(0, 4), (1, 5), (0, 6)] := rfl
example : pending.view 0 0 = some 6 ∧ pending.view 1 0 = some 0 := ⟨rfl, rfl⟩
example : ∀ b, ¬ TSOStep pending (.sync 0 (.release 0)) b := by
  intro b step
  cases step with | sync empty _ => contradiction

end Silmaril.SSA.MemoryDialects
