module

public import Silmaril.SSA.SchedulerRecords.Exchange.Defs

/-! # Exchanging two stored values while keeping both addresses fixed

An independent client of Neel Krishnaswami's *ssa-v2* heap and record rules.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

@[expose] public noncomputable section
namespace SSA.SchedulerRecords.Exchange.Cells
open Ref SSA.Std ReturningRecords.Scheduler
local notation "I" => model ℕ
abbrev Loc : sig.Ty := .base .loc
abbrev V : sig.Ty := .base .val
abbrev Exit : sig.LTy := .arr V
abbrev exits : LTyR I [Loc] Exit := .arr V .top .one

def num {Γ : Ctx sig} (n : ℕ) : Tm sig .pure Γ V := .pop (S := sig) (.num n) .unit

/-- Own the argument address and the address in the environment. -/
def cells (m n : ℕ) : Assn I [Loc, Loc] :=
  (pt (.var .z) (num m)).star (pt (.var (.s .z)) (num n))

def heap (m n : ℕ) : Heap ℕ :=
  (Heap.single 6 (.num m)).union (Heap.single 9 (.num n))

abbrev record (m n : ℕ) (φ : Fx) : LTyR I [Loc] (.arr Loc) := .arr Loc (cells m n) φ

/-- A mixed pair either reads a cell or returns a fixed number. -/
def mixed (read second : Bool) : Reg sig [.unit, .unit, Bit, Bit, Loc, Loc] Exit :=
  if read then
    .op (S := sig) .read (.var (.s (.s (.s (.s (if second then .s .z else .z))))))
      (.app .stoup (.var .z))
  else .app .stoup (num (if second then 1 else 0))

/-- Return 2 on two false replies, 3 on two true replies. -/
def tail (read : Bool) : Reg sig [Bit, Bit, Loc, Loc] Exit :=
  .case (.var (.s .z))
    (.case (.var (.s .z)) (.app .stoup (num 2)) (mixed read false))
    (.case (.var (.s .z)) (mixed read true) (.app .stoup (num 3)))

abbrev term (read : Bool) : RTm I [Loc] Exit (.lab (.arr Loc)) := .lam (queries (tail read))

end SSA.SchedulerRecords.Exchange.Cells
