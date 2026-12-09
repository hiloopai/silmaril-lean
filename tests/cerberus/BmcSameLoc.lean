module

public import Silmaril.Cerberus.Bmc.SameLoc.Thms

namespace Silmaril.Tests.Cerberus.BmcSameLoc

open Silmaril.Cerberus.Bmc
open SameLoc

private def span (base max : Int) : Span := ⟨⟨base⟩, ⟨max⟩⟩

-- Mixed pairs test the read's base in the *write's* span in both orientations.
-- A read that extends beyond the write still matches at the inclusive upper bound.
example : checkPair .load .store (span 3 9) (span (-2) 3) true = true := by decide
example : checkPair .store .load (span (-2) 3) (span 3 9) true = true := by decide
example : checkPair .load .store (span 4 9) (span (-2) 3) false = true := by decide
-- Reverse containment is not enough: only the read's span contains the write's base.
example : checkPair .load .store (span (-3) 3) (span (-2) 3) false = true := by decide
example : checkPair .store .load (span (-2) 3) (span (-3) 3) false = true := by decide
-- Read/read ignores both maxima; write/write accepts either containment direction.
example : checkPair .load .load (span (-2) 0) (span (-2) 4) true = true := by decide
example : checkPair .load .load (span (-2) 0) (span 0 4) false = true := by decide
example : checkPair .store .store (span (-2) 0) (span 0 4) true = true := by decide
example : checkPair .store .store (span 0 4) (span (-2) 0) true = true := by decide
example : checkPair .store .store (span (-2) 0) (span 1 4) false = true := by decide

-- RMW has no case priority. A positive-sized, unequal-base, overlapping pair
-- asks for both false (RR) and true (mixed/WW); neither bit passes.
example : (checkPair .rmw .rmw (span 0 3) (span 2 4) true,
    checkPair .rmw .rmw (span 0 3) (span 2 4) false) = (false, false) := by decide
example : (checkPair .rmw .load (span 0 3) (span 2 4) true,
    checkPair .rmw .load (span 0 3) (span 2 4) false) = (false, false) := by decide
example : (checkPair .rmw .store (span 0 3) (span 2 4) true,
    checkPair .rmw .store (span 0 3) (span 2 4) false) = (false, false) := by decide
example : checkPair .rmw .rmw (span 0 3) (span 0 4) true = true := by decide
example : checkPair .rmw .rmw (span 0 3) (span 4 7) false = true := by decide
example : (build (n := 2) (fun _ => .rmw)
    (fun i => if i = 0 then span 0 3 else span 2 4)).isNone = true := by decide

-- Exercise actual candidate forms and the witness projection. The three
-- nonmemory events have the same supplied address as both memory events.
private def candidate : ConcreteRC11.Candidate 5 where
  event := fun i => ⟨if i = 0 then .initial else .ordinary 0,
    match i.val with
    | 0 => .store .na
    | 1 => .rmw .seqCst
    | 2 => .fence .seqCst
    | 3 => .kill
    | _ => .memop⟩
  sameLoc := fun _ _ => true
  rfInv := fun _ => 0
  coClock := fun i => i.val
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def spans : Fin 5 → Span := fun _ => span 0 3

example : checkWitness candidate.witness spans = false := by decide
example : (buildCandidate candidate spans).isSome = true := by decide
example : ((buildCandidate candidate spans).map fun c =>
    (checkWitness c.witness spans,
      (Cat.vertices 5).all fun a => (Cat.vertices 5).all fun b =>
        c.witness.sameLoc a b == (a.val < 2 && b.val < 2))) = some (true, true) := by decide

end Silmaril.Tests.Cerberus.BmcSameLoc
