module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Bytes

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Step

/-! # Currency across an installed mutex -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

variable {x y : RawState X}

/-- Lift one raw typed turn from the given history, preserving the carrier and all trees. -/
theorem lift_turn (inv : Invariant root lock x) (h : Aligned root lock x u c)
    (go : (Protocol.schedule (raw root)).Tr x z y)
    (ok : Allowed lock c.mem.dom z) (sc : lift Protocol.step u z v) :
    ∃ d, Turn root c z d ∧ Aligned root lock y v d ∧ d.mem.dom = c.mem.dom :=
  Proofs.lift_turn inv h go ok sc

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
