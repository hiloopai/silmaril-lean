module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.ReturningRecords.Example.Defs
public import Silmaril.SSA.HandlerChains.Examples.Defs

/-! # Opposite stoup tags before a genuine scheduler choice

Independent clients of Neel Krishnaswami's base calculus.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

@[expose] public noncomputable section
namespace SSA.SchedulerRecords.Example
open SSA.Std Ref ReturningRecords.Scheduler
open ReturningRecords.Example (Loc K loop direct)
open Silmaril.SSA.AssertionCompleteness (realize)

variable {Γ : Ctx sig}

/-- Pass a tag *and* the original address. -/
def send (b : Bool) : Lbl sig Γ (.arr (.prod Bit Loc)) K :=
  .lam (.app .stoup (.pair (bit b) (.var .z)))

/-- Keep only the address. -/
def dropTag : Lbl sig Γ K (.arr (.prod Bit Loc)) :=
  .lam (.letpair (.var .z) (.app .stoup (.var .z)))

/-- The two callers use opposite projections and jump with opposite
tags. Both forward the original argument to the scheduler. -/
def caller (b : Bool) : Lbl sig Γ (.prod K K) K :=
  .slet (if b then .snd (.pair .top (route none K)) else .fst (.pair (route none K) .top))
    (.slet dropTag (send b))

/-- On the left reply forward the address. On the right, allocate a
cell pointing to it and return its key. One implementation uses a loop. -/
def impl (b reply : Bool) : Lbl sig Γ K K :=
  if reply then (if b then direct else loop) else .stoup

def program (b : Bool) : Lbl sig Γ K K :=
  .slet (.pair (impl b false) (impl b true)) (caller b)

abbrev exits : LTyR (model ℕ) Γ K := .arr Loc .top .none
abbrev inputs (n : ℕ) (φ : Fx) := LTyR.arr Loc (RecordBasis.Example.cell n) φ
abbrev term (b : Bool) : RTm (model ℕ) Γ K (.lab K) := realize (model ℕ) (program b)
abbrev forward : RTm (model ℕ) (Loc :: Γ) K .reg := .app .stoup (.var .z)

/-- The guard can depend on a logical witness. -/
def middle (P : Assn (model ℕ) (Loc :: Γ)) (b : Bool) : RTm (model ℕ) Γ K (.lab K) :=
  choose (fun reply => if reply then realize (model ℕ) (impl b true)
    else .lam (HandlerChains.Cells.guard P forward))

/-- The hidden address is the key of the singleton. The argument
need not equal that key. -/
def keyed : Assn (model ℕ) [Loc, Loc] where
  sat δ := {w | w = Heap.single δ.1.2 (.num 0) ∨ w = Heap.single δ.1.2 (.num 1)}
  smul_mem π δ w h := by
    rcases h with (rfl | rfl)
    · exact .inl (Heap.smul_single ..)
    · exact .inr (Heap.smul_single ..)

end SSA.SchedulerRecords.Example
