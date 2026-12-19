module

public import Silmaril.SSA.FeedbackMeet.Defs
public import Silmaril.SSA.RecordBasis.Example.Defs
public import Silmaril.SSA.ReturningRecords.Scheduler.Defs
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-! # A loop with incompatible simulation grades

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

@[expose] public noncomputable section
namespace SSA.FeedbackMeet.Cells

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "I" => model ℕ

abbrev Slot : sig.LTy := .arr Loc
abbrev Port : sig.LTy := .arr Bit
abbrev State : sig.LTy := .prod (.prod Slot Port) Port

def admits (n : ℕ) : Assn I [Loc] := (RecordBasis.Example.cell n).star .top

def bank (P : Assn I [Loc]) (A B : Assn I [Bit]) : LTyR I [] State :=
  .prod (.prod (.arr Loc P .none) (.arr Bit A .none)) (.arr Bit B .none)

/-- An address at an unrooted zero cell, or the first bit entry. -/
def first : LTyR I [] State := bank (admits 0) .top .bot

/-- An address at an unrooted one cell, or the second bit entry. -/
def second : LTyR I [] State := bank (admits 1) .bot .top

def both : LTyR I [] State := first.meet second

abbrev exits : LTyR I [] Port := .arr Bit .top .one

/-- Leave the new cell in the heap. Forward the original argument. -/
def grow : RTm I [] Slot (.lab Slot) :=
  .lam (.op .alloc (numT 0) (.app .stoup (.var (.s .z))))

/-- Ignore the bit argument and return a physical scheduler reply. -/
def toss : RTm I [] Port (.lab Port) :=
  .lam (Silmaril.SSA.AssertionCompleteness.realize I (query false))

/-- Allocate and re-enter, exit through the seed with a new bit,
or jump straight back without touching the input. -/
def body : RTm I [] (.prod Port State) (.lab State) :=
  .pair (.pair (.slet (.fst (.fst (.snd .stoup))) grow) (.slet (.fst .stoup) toss))
    (.snd (.snd .stoup))

/-- Add a cell on the first entry and replace the bit on the last. -/
def mediator : RTm I [] State (.lab State) :=
  .pair (.pair (.slet (.fst (.fst .stoup)) grow) (.snd (.fst .stoup))) (.slet (.snd .stoup) toss)

def loop : RTm I [] Port (.lab State) := .fix .stoup body

def shifted : RTm I [] Port (.lab State) := .slet loop mediator

end SSA.FeedbackMeet.Cells
