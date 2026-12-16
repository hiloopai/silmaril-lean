module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Fragment

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Reflect

/-! # Recovering the pending Sail instruction from a RAV thread -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {u v : Mem}

variable {C : Code X} {x y : RawState X}

/-- No pending thread faults, including a thread waiting on the held mutex. -/
theorem safe_at (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (h : Aligned root lock x u c) :
    ¬ SSA.RAV.RPoolFault (SSA.RAV.mach Nat) c.control c.mem :=
  Proofs.safe_at check ready h

/-- Reflect any step of the unlabelled scheduler, retaining its actual successor
history and proving that the binder is empty. -/
theorem reflect_step {B : Finset Nat} (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (h : Aligned root lock x u c)
    (step : SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem B d.control d.mem) :
    B = ∅ ∧ d.mem.dom = c.mem.dom ∧ ∃ y v z, (Protocol.schedule (raw root)).Tr x z y ∧
      Allowed lock c.mem.dom z ∧ Turn root c z d ∧ Aligned root lock y v d :=
  Proofs.reflect_step check ready h step

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
