module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Reflect
public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Preserve

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Programs

/-! # Program-wide reflection and fault freedom -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {u v : Mem}

variable {C : Code X} {x y : RawState X}

/-- Every reachable concrete RAV configuration has a raw Sail path. -/
theorem reflect_reach (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c)
    (go : SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) c.control c.mem d.control d.mem) :
    d.mem.dom = c.mem.dom ∧ ∃ ts y v, Ready root lock C y ∧ Path root lock x u c ts y v d :=
  Proofs.reflect_reach check ready init go

/-- Program-wide absence of RAV faults. Sail race freedom follows from ready.guarded. -/
theorem no_faults (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) :
    ¬ SSA.RAV.RPoolFaults (SSA.RAV.mach Nat) c.control c.mem :=
  Proofs.no_faults check ready init

variable {r : Nat → Config X} {B : Nat → Finset Nat}

/-- Preserve an entire given concrete execution. Choose one raw control stream
and reconstruct the same ticks and byte observations on all three Sail bases. -/
theorem reflect_stream (check : Closed lock (r 0).mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u (r 0))
    (go : ∀ n, SSA.RAV.RPoolStep (SSA.RAV.mach Nat) (r n).control (r n).mem (B n)
      (r (n + 1)).control (r (n + 1)).mem) :
    ∃ q k m, q 0 = x ∧ m 0 = u ∧ (∀ n, Aligned root lock (q n) (m n) (r n)) ∧
      (∀ n, B n = ∅ ∧ Turn root (r n) (k n) (r (n + 1))) ∧
      (∀ b, RawRuns b root q k u) ∧ (∀ b p, Checked b p root (fun n => annotate lock (q n)) k m) :=
  Proofs.reflect_stream check ready init go

variable {q : Nat → RawState X} {k : Nat → Tick} {b : RaceLadder.Model}

/-- No tick restriction is needed for programs that never acknowledge finish. -/
theorem program_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C (q 0))
    (init : Aligned root lock (q 0) u c)
    (ongoing : ∀ h t, C h t → ¬ SSA.Ended t) :
    RawRuns b root q k u ↔ ∃ m, m 0 = u ∧ Lifted root lock c q k m :=
  Proofs.program_iff check ready init ongoing

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
