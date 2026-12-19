module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.TypedCompleteness.Existing.Defs

/-! # Two independent queries whose order may be unobservable

Independent definitions for Neel Krishnaswami's *ssa-v2* base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

@[expose] public noncomputable section
namespace SSA.SchedulerRecords.Exchange
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "I" => model N

/-- Two physical queries at the head of a region. The newer bit is at index zero. -/
def queries (r : Reg sig (Bit :: Bit :: Γ) l) : RTm I Γ l .reg :=
  .op .ch .unit (.op .ch .unit (realize I r))

/-- At each owned input, a common nominal return determines the
number of true replies. A mixed pair need not reveal their order. -/
def Counts (P : Assn I Γ) (r s : Reg sig (Bit :: Bit :: Γ) l) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ (a b c d : Reply) o,
    (model N).M.ExitsTo ((realize I r).den ((γ, a), b)) w o →
    (model N).M.ExitsTo ((realize I s).den ((γ, c), d)) w o →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Compare the two continuations at all four reply pairs on this input. -/
def Aligned (r s : Reg sig (Bit :: Bit :: Γ) l) (γ : (model N).env Γ) (w : Heap N) : Prop :=
  ∀ a b : Reply, (model N).M.out ((realize I r).den ((γ, a), b)) w =
    (model N).M.out ((realize I s).den ((γ, a), b)) w

end SSA.SchedulerRecords.Exchange
