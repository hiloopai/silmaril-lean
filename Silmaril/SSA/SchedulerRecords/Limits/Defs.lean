module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Example.Defs

/-! # Boundaries of scheduler resolution in Neel Krishnaswami's base calculus

Independent clients. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

@[expose] public noncomputable section
namespace SSA.SchedulerRecords.Limits
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
local notation "I" => model ℕ

abbrev In : sig.LTy := .arr Addr
abbrev allInputs : LTyR I [] In := .arr Addr .top .none

/-- Ignore the address and return the given bit. -/
def report (b : Bool) : Lbl sig [] Exit In := .lam (.app .stoup (bit b))

/-- Ask twice. If enabled, report whether the two replies differed.
When disabled, always report false. -/
def twice (enabled : Bool) : RTm I [] Exit (.lab In) :=
  choose (fun b => choose (fun c => realize I (report (enabled && (b != c)))))

/-- Use the first (false) or second (true) physical reply. -/
def pick (last : Bool) : RTm I [Bit, Bit, Addr] Exit .reg :=
  .app .stoup (if last then .var .z else .var (.s .z))

/-- Ask twice with no heap dependency between calls. -/
def asks (r : RTm I [Bit, Bit, Addr] Exit .reg) : RTm I [] Exit (.lab In) :=
  .lam (.op .ch .unit (.op .ch .unit r))

/-- Bind the first and second replies by position. -/
def bindReplies (b c : Bool) (r : RTm I [Bit, Bit, Addr] Exit .reg) : RTm I [] Exit (.lab In) :=
  .lam (.let_ (bit b) (.let_ (bit c) r))

open BasePreservation.JointExits BasePreservation.ObservedBlock.Example

/-- The first reply invokes the producer of Silmaril's S2 test or its
one-name specification. The second returns without allocating. -/
def handler (n : ℕ) (spec reply : Bool) : RTm I Params (.arr .unit) (.lab In) :=
  if reply then .lam (.app .stoup .unit)
  else if spec then .lam (RTm.specTm (input ℕ) (output ℕ n)).wk
  else .lam (inlined ℕ n).c.wk

/-- A genuine scheduled equation in the original two-address context. -/
def comparison (n : ℕ) (φ : Fx) : Site.J ℕ :=
  .eqLab (.arr .unit .top .one) (choose (handler n false)) (choose (handler n true))
    (.arr Addr (input ℕ).wk φ)

end SSA.SchedulerRecords.Limits
