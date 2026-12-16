module

public import Silmaril.Process.PthreadCSL.Observation
import Silmaril.Proofs.Process.PthreadCSL.Bridge

/-! # Result and owner correspondence for a nonrecursive mutex -/

public section

namespace Silmaril.Process.PthreadCSL

open Mt.Pthread Machine.PthreadCSL
open Machine.MemInterface.V2.Sail
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {k t r : Nat} {m n : PSt} {req : Request}

/-- Every completed nonrecursive call preserves its result and entire owner
table under observation. NORMAL invalid unlock faults are outside this implication. -/
theorem projects (b : Mem) (nr : (m.mtx k).kind ≠ .recursive) (depth : (m.mtx k).depth ≤ 1)
    (h : (spec req).step t [k] m r n) :
    ∃ x, code x = r ∧ Reply Mutex.scSync t k req (observe b m) x (observe b n) :=
  Proofs.projects b nr depth h

/-- In ERRORCHECK the projected relation has no extra outcomes. -/
theorem realizes {b : Mem} {u : Shared Nat Mem Unit} {x : Status}
    (kind : (m.mtx k).kind = .errorcheck) (depth : (m.mtx k).depth ≤ 1)
    (h : Reply Mutex.scSync t k req (observe b m) x u) :
    ∃ n, (spec req).step t [k] m (code x) n ∧ observe b n = u :=
  Proofs.realizes kind depth h

end Silmaril.Process.PthreadCSL
