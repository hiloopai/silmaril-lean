module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Leaf.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCLeafCode

/-! # The explicit choice-goal and assignment codes agree with the numeric functions -/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.LeafCode

open PartrecCode
open Silmaril.Logic.Halting.ZFC.Certificates

theorem choiceGoal_eval (scope index : Nat) :
    choiceGoal.eval (Nat.pair scope index) =
      Part.some (Encodable.encode (Godel.choiceGoalCode scope index)) :=
  Proofs.Computability.BusyBeaver.ZFC.LeafCode.choiceGoal_eval scope index

/-- The decoder agrees with `decodeRawAssignment` on every raw code, including the length and
scope checks. Present images are returned in their encoded form. -/
theorem decodeAssignment_eval (scope count code : Nat) :
    decodeAssignment.eval (Nat.pair scope (Nat.pair count code)) =
      Part.some (encOptList ((Godel.decodeRawAssignment scope count code).map
        (List.map Encodable.encode))) :=
  Proofs.Computability.BusyBeaver.ZFC.LeafCode.decodeAssignment_eval scope count code

end Silmaril.Computability.BusyBeaver.ZFC.LeafCode
