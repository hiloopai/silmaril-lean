module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs

/-! # Certificate search and dovetailing -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- Search for the least accepted certificate for one word. -/
noncomputable def haltingSearch (word : List Bool) : Part Nat :=
  Nat.rfind fun index => Part.some (checkCertificate word index)

namespace Search

/-- At each stage test the same index on both sides. The result tags the
successful side (false for left, true for right) and records the index.
When both tests succeed at the same stage, return the left result. -/
def dovetailStage {α : Type*} (left right : α → Nat → Bool) (input : α) (index : Nat) :
    Option (Bool × Nat) :=
  if left input index then some (false, index)
  else if right input index then some (true, index)
  else none

/-- Run two total certificate tests in lockstep, returning the first success. -/
noncomputable def dovetail {α : Type*} (left right : α → Nat → Bool) (input : α) :
    Part (Bool × Nat) :=
  Nat.rfindOpt (dovetailStage left right input)

/-- Search for a halting certificate on either of two BLC words. -/
noncomputable def dovetailHalting (words : List Bool × List Bool) : Part (Bool × Nat) :=
  dovetail (fun input => checkCertificate input.1) (fun input => checkCertificate input.2) words

end Search
end Silmaril.Calculi.BusyBeaver.BinaryLambda
