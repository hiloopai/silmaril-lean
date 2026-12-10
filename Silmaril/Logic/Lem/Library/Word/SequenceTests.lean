module

public import Silmaril.Logic.Lem.Library.Word.Representation
public import Silmaril.Logic.Lem.Library.Word.SequenceLogic
public import Silmaril.Logic.Lem.Shallow.Defs
meta import Silmaril.Logic.Lem.Library.Word.Representation
meta import Silmaril.Logic.Lem.Library.Word.SequenceOps
meta import Silmaril.Logic.Lem.Shallow.Defs

/-! # Constructor round trips in parsed files and boundary cases of Word.lem -/

namespace Silmaril.Logic.Lem.Library.Word.SequenceTests
open BitSeq Core Elaboration Representation

example : integer true [false,true,false,true] = -6 := by decide
example : testBit ⟨some 0,true,[false]⟩ 0 = none := by decide
example : toInteger ⟨some 0,true,[false]⟩ = -1 := by decide
example : resize (some 0) ⟨none,true,[false,true]⟩ = ⟨none,true,[false]⟩ := by decide
example : BitSeq.setBit ⟨none,false,[]⟩ 0 true = ⟨none,false,[]⟩ := by decide
example : BitSeq.setBit ⟨some 3,false,[true]⟩ 2 true = ⟨some 3,false,[true]⟩ := by decide
#guard fromInteger (some 2) (-5) == ⟨some 2,true,[]⟩
#guard fromInteger (some 3) (-5) == ⟨some 3,false,[true,true]⟩
#guard (divide .isabelle (fromInteger none (-11)) (fromInteger none 4)).toInteger == -3
#guard (Arithmetic.signedDivide.run (BitVec.ofInt 8 (-11)) 4#8).toInt == -2
#guard (shiftLogical (fromInteger (some 4) (-1)) 4).toInteger == 7
#guard (combine Bool.xor (fromInteger (some 4) 5) (fromInteger (some 3) (-2))).toInteger == -5

-- Trimming a redundant low bit changes the effect of a later update.
-- Raw structural equality must remain distinct from equality after cleaning.
example : let x := BitSeq.mk (some 4) false [false]
    machine 4 x = machine 4 x.clean ∧
      machine 4 (x.setBit 0 true) ≠ machine 4 (x.clean.setBit 0 true) := by decide

example : let x := BitSeq.mk (some 4) false [false, false, true]
    machine 4 (shiftLeft x 1) = 0#4 ∧ Shift.left.run (machine 4 x) 1 = 8#4 := by decide

example : let x := BitSeq.mk (some 4) true []
    machine 4 (shiftLogical x 2) = 7#4 ∧ Shift.right.run (machine 4 x) 2 = 3#4 := by decide

example : (zeroEquiv.symm true).val.toInteger = -1 ∧ (zeroEquiv.symm false).val.toInteger = 0 := by decide

example (x : BitSeq) (n : Nat) : machine n (combine Bool.xor x x) = 0 := by
  rw [show Bool.xor = logical .lxor from rfl, combine_machine]; simp [LogicOp.run]

@[expose] public def client := "
open import Maybe Word
val mk : nat -> bitSequence
let mk n = BitSeq (Just n) true [false;true]
val unbounded : bitSequence
let unbounded = BitSeq Nothing false [true;false]
val sign : bitSequence -> bool
let sign (BitSeq len s bl) = s
assert negative : sign unbounded"

@[expose] public def run (t : Surface.Target) (files : List Surface.File) : Check Bool := do
  let source ← Surface.parseFileNamed "client.lem" client
  let fs := files ++ [source]
  (Datatype.Adapter.prepare t .unit fs).bind fun plan =>
    (linkFilesWith _ plan.types (plan.withPatterns t).hooks fs).bind fun dev => do
      let some shapes := discover? plan | reject default "wrong datatype schema"
      let some makeSeq := Shallow.value? dev ["Client","mk"] ⟨0, .arr .nat bitSequence⟩
        | reject default "missing mk"
      let some unbounded := Shallow.value? dev ["Client","unbounded"] ⟨0, bitSequence⟩
        | reject default "missing unbounded"
      let read := shapes.iso.symm
      return read (makeSeq.apply Fin.elim0 (0 : Nat)) == ⟨some 0, true, [false, true]⟩ &&
        read (makeSeq.apply Fin.elim0 (3 : Nat)) == ⟨some 3, true, [false, true]⟩ &&
        read (unbounded.apply Fin.elim0) == ⟨none, false, [true, false]⟩ &&
        dev.claims.map Claim.run == [false]

private def exampleFile (t : Surface.Target)
    (maybeSrc := "type maybe 'a = Nothing | Just of 'a") :=
  (parseSources [("maybe.lem", maybeSrc),
    ("word.lem", "open import Maybe type bitSequence = BitSeq of maybe nat * bool * list bool")]).bind (run t)

#guard (exampleFile .hol).toOption == some true
#guard (exampleFile .isabelle).toOption == some true
#guard !(exampleFile .hol "type maybe 'a = Just of 'a | Nothing").isOk

end Silmaril.Logic.Lem.Library.Word.SequenceTests
