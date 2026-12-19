module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
public import Silmaril.SSA.RecordBasis.Example.Defs
public import Silmaril.SSA.SchedulerRecords.Defs

/-! # An unrooted entry that can always recur

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

@[expose] public noncomputable section
namespace SSA.FeedbackMeet.Overlap

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ

abbrev Key : sig.LTy := .arr Loc
abbrev Ends : sig.LTy := .prod Key Key
abbrev State : sig.LTy := .prod Key Ends
abbrev Open : sig.LTy := Cycles.exits Key Key Ends

abbrev out : LTyR I [] Key := .arr Loc .top .none

/-- Allow entry into one of the two remaining ports at every heap. -/
def gate (side : Bool) : LTyR I [] Ends :=
  if side then .prod (empty I [] Key) out else .prod out (empty I [] Key)

/-- At the recurrent entry own exactly one cell of the indicated color at any key. -/
def record (side : Bool) (φ : Fx) : LTyR I [] State :=
  .prod (.arr Loc (RecordBasis.Example.cell (if side then 1 else 0)) φ) (gate side)

/-- Return the original key at one entry. The other one jumps back
to it. Reversing the order changes both open-round outcomes. -/
def tail (side : Bool) : RTm I [] Open (.lab Ends) :=
  if side then .pair (.snd (.snd (.snd .stoup))) (.fst (.fst .stoup))
  else .pair (.fst (.fst .stoup)) (.fst (.snd (.snd .stoup)))

/-- Both exits ask for the original key but at different records. -/
def leave (side : Bool) : RTm I [] Open (.lab Key) :=
  if side then .snd (.snd (.snd (.snd (.fst .stoup))))
  else .fst (.snd (.fst (.snd (.fst .stoup))))

/-- Recur again on the same input or transfer to one of two other entries. -/
def recur : RTm I [] Open (.lab Key) :=
  SchedulerRecords.choose (fun b => if b then SchedulerRecords.choose leave else .fst (.snd .stoup))

def step (side : Bool) : RTm I [] (.prod Key State) (.lab State) :=
  tie (.pair recur (tail side))

def loop (side : Bool) : RTm I [] Key (.lab State) := .fix .stoup (step side)

end SSA.FeedbackMeet.Overlap
