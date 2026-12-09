module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Defs
public import Silmaril.Logic.SetTheory.Inductive.ZFC
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

/-! # Explicit codes for the choice goal and the raw assignment decoder -/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.LeafCode

open Nat.Partrec (Code)
open PartrecCode
open Silmaril.Logic.SetTheory.Inductive

/-- `choiceGoalCode` on `pair scope index`. The native choice body is a binary constant. -/
def choiceGoal : Code :=
  ifZero (call₂ sub .left .right) .zero
    (SubstCode.subst.comp ((binConst (Logic.Halting.ZFC.Certificates.Godel.encodeFormula
      ZFC.choiceBody)).pair (cons .right .zero)))

/-- Fold step on `pair entry (pair scope ok)`: keep `ok` only for images at most the scope. -/
def boundStep : Code :=
  (Code.left.comp .right).pair (call₂ mul (Code.right.comp .right)
    (isZero.comp (call₂ sub .left (Code.left.comp .right))))

/-- One exactly when every encoded image is at most `scope`, on `pair (encList l) scope`. -/
def allBounded : Code :=
  Code.right.comp ((listFold boundStep).comp (Code.left.pair (Code.right.pair (.const 1))))

/-- `decodeRawAssignment` on `pair scope (pair count code)`, as an optional stack of encoded
images. -/
def decodeAssignment : Code :=
  let raw := Code.right.comp .right
  ifZero (call₂ dist (listLength.comp raw) (Code.left.comp .right))
    (ifZero (call₂ dist (allBounded.comp (raw.pair .left)) (.const 1)) (Code.succ.comp raw) .zero)
    .zero

end Silmaril.Computability.BusyBeaver.ZFC.LeafCode
