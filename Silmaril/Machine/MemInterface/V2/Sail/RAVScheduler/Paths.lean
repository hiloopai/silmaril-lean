module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Step

/-! # Public cuts and adjacent steps of one history stream -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Keep the actual Sail control path and every projected heap.
No two prefixes choose their clocks independently. -/
def Lifted (root lock : Nat) (c : Config X) (q : Nat → RawState X) (k : Nat → Tick)
    (m : Nat → Mem) : Prop :=
  (∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1))) ∧
    ∃ r : Nat → Config X, r 0 = c ∧ (∀ n, Aligned root lock (q n) (m n) (r n)) ∧
      ∀ n, Turn root (r n) (k n) (r (n + 1))

/-- A finite path checks the same projections at interior cuts. -/
inductive Path (root lock : Nat) :
    RawState X → Mem → Config X → List Tick → RawState X → Mem → Config X → Prop
  | nil {x u c} : Aligned root lock x u c → Path root lock x u c [] x u c
  | cons {x u c y v d z w e t ts} : Aligned root lock x u c →
      (Protocol.schedule (raw root)).Tr x t y → Turn root c t d →
      Path root lock y v d ts z w e → Path root lock x u c (t :: ts) z w e

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
