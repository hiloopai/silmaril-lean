module

public import Silmaril.Cerberus.Bmc.LoadedValues.Thms

namespace Silmaril.Tests.Cerberus.BmcLoadedValues

open Silmaril.Cerberus.Bmc
open LoadedValues

private def candidate : ConcreteRC11.Candidate 2 where
  event := fun i => if i = 0 then ⟨.initial, .store .na⟩ else ⟨.ordinary 0, .load .na⟩
  sameLoc := fun _ _ => false
  rfInv := fun _ => 0
  coClock := fun i => i.val
  value := ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩

private def snap (rd : ReadPayload Nat) (wr : Option (Write Nat)) : Snapshot 2 Nat where
  span := fun i => if i = 0 then ⟨⟨10⟩, ⟨17⟩⟩ else ⟨⟨14⟩, ⟨17⟩⟩
  read := fun i => if i = 1 then some ⟨rd, ⟨0, 20⟩⟩ else none
  write := fun i => if i = 0 then wr else none

private def checked (d : Snapshot 2 Nat) : Option Bool := do
  let loc ← SameLoc.buildCandidate candidate d.span
  let full ← buildCandidate d loc
  return full.witness.check (fun _ => true) (· == 0)

-- The array at index 4 is selected using the raw address difference, not
-- the difference divided by the read width (4). The store is initial.
private def array (four : Scalar Nat) : Write Nat :=
  .specifiedArray fun i => if i = 4 then some four else if i = 1 then some (.specified 8) else none

example : checked (snap (.specified 7) (some (array (.specified 7)))) = some true := by decide
example : checked (snap (.specified 8) (some (array (.specified 7)))) = some false := by decide
example : checked (snap (.specified 7) (some (.scalar (.specified 7)))) = some true := by decide
example : checked (snap (.specified 21) (some (.scalar (.specified 21)))) = some true := by decide

-- Specified array with unspecified element versus whole scalar unspecified.
private def tags (wr : Write Nat) : Option (Bool × Bool) :=
  (build (snap (.specified 20) (some wr)) candidate.witness.kind).map fun f =>
    (f.wholeWriteUnspecified 0, f.indexedWriteUnspecified 1 0)

example : tags (array (.unspecified 3)) = some (false, true) := by decide
example : tags (.scalar (.unspecified 3)) = some (true, true) := by decide
example : checked (snap (.specified 20) (some (array (.unspecified 3)))) = some true := by decide
example : checked (snap (.specified 0) (some (.scalar (.unspecified 3)))) = some true := by decide
example : checked (snap (.specified (-1)) (some (.scalar (.unspecified 3)))) = some false := by decide
example : checked (snap (.specified 21) (some (.scalar (.unspecified 3)))) = some false := by decide
example : checked (snap (.unspecified 3 20) (some (.scalar (.unspecified 3)))) = some false := by decide
example : checked (snap (.unspecified 3 20) (some (array (.specified 20)))) = some false := by decide

-- The accessor on the unspecified read is supplied explicitly. It does not
-- replace the tagged payload for equality and cannot make the read specified.
private def unspecifiedFacts (tag : Nat) : Option (Bool × Bool × Option Bool) :=
  (build (snap (.unspecified 3 21) (some (array (.unspecified tag)))) candidate.witness.kind).map
    fun f => (f.readSpecified 1, f.readEqIndexed 1 0, f.integerRange 1)

example : unspecifiedFacts 3 = some (false, true, some false) := by decide
example : unspecifiedFacts 4 = some (false, false, some false) := by decide

-- Negative indices are evaluated as integers, not converted to natural numbers.
-- This snapshot need not satisfy the separate same-location assertion for RF.
example : let d := snap (.specified 7) (some (.specifiedArray fun i =>
                         if i = -4 then some (.specified 7) else none))
          ({ d with span := fun i => d.span (if i = 0 then 1 else 0) }).indexed 1 0 =
            some (.specified 7) := by decide

-- Unsupported/missing results do not become false equality facts.
example : checked (snap (.specified 7) (some (.specifiedArray fun _ => none))) = none := by decide
example : checked (snap (.specified 7) none) = none := by decide
example : checked { snap (.specified 7) (some (.scalar (.specified 7))) with
    read := fun _ => none } = none := by decide

end Silmaril.Tests.Cerberus.BmcLoadedValues
