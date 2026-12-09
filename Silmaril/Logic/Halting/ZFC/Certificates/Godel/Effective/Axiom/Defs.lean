module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs

/-! # Numeric validation of native ZFC axiom leaves -/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

private def tagged (tag payload : Nat) : Nat := 32 * payload + tag
private def namedPair (tag left right : Nat) : Nat := tagged tag (Nat.pair left right)
private abbrev namedEq := namedPair 1
private abbrev namedMem := namedPair 2
private abbrev namedNeg := tagged 3
private abbrev namedImp := namedPair 4
private abbrev namedIff := namedPair 5
private abbrev namedConj := namedPair 6
private abbrev namedDisj := namedPair 7
private abbrev namedAll := namedPair 8
private abbrev namedEx := namedPair 9

private def extCode (x y z : Nat) : Nat :=
  namedImp (namedAll z (namedIff (namedMem z x) (namedMem z y))) (namedEq x y)

private def repCode (x y z w p : Nat) : Nat :=
  namedImp (namedAll w (namedEx y (namedAll z (namedImp (namedAll y p) (namedEq z y)))))
    (namedEx y (namedAll z (namedIff (namedMem z y) (namedEx w (namedConj (namedMem w x) (namedAll y p))))))

private def sepCode (x y z p : Nat) : Nat :=
  namedEx y (namedAll x (namedIff (namedMem x y) (namedConj (namedMem x z) p)))

private def nulCode (x y : Nat) : Nat :=
  namedEx x (namedAll y (namedNeg (namedMem y x)))

private def powCode (x y z w : Nat) : Nat :=
  namedEx y (namedAll z (namedImp (namedAll w (namedImp (namedMem w z) (namedMem w x))) (namedMem z y)))

private def pairCode (x y z w : Nat) : Nat :=
  namedEx z (namedAll w (namedImp (namedDisj (namedEq w x) (namedEq w y)) (namedMem w z)))

private def unionCode (x y z w : Nat) : Nat :=
  namedEx y (namedAll z (namedImp (namedEx w (namedConj (namedMem z w) (namedMem w x))) (namedMem z y)))

private def regCode (x y z : Nat) : Nat :=
  namedImp (namedEx y (namedMem y x))
    (namedEx y (namedConj (namedMem y x) (namedAll z (namedImp (namedMem z y) (namedNeg (namedMem z x))))))

private def infCode (x y z w : Nat) : Nat :=
  namedEx y (namedConj (namedMem x y)
    (namedAll z (namedImp (namedMem z y) (namedEx w (namedConj (namedMem z w) (namedMem w y))))))

private def distinctNames (k : Nat) (names : List Nat) : Bool :=
  names.all (fun x => decide (x < k)) && decide names.Nodup

private def analyzePredicate (k p : Nat) : Option (List Nat) :=
  (summarizeNamed (List.replicate k none) p).map Prod.fst

/-- Read a schema payload, check its syntactic side conditions, and build the
named code. The two pairing inputs may coincide. Separation includes bound
occurrences in its freshness test. -/
def namedSchemaCode (k code : Nat) : Option Nat :=
  let fields := (code / 32).unpair
  let x := fields.1
  let yz := fields.2.unpair
  let zw := yz.2.unpair
  let wp := zw.2.unpair
  match code % 32 with
  | 1 => if distinctNames k [x, yz.1, yz.2] then some (extCode x yz.1 yz.2) else none
  | 2 =>
    if distinctNames k [x, yz.1, zw.1, wp.1] then
      (analyzePredicate k wp.2).map fun _ => repCode x yz.1 zw.1 wp.1 wp.2
    else none
  | 3 =>
    if distinctNames k [x, yz.1, zw.1] then
      (analyzePredicate k zw.2).bind fun names =>
        if yz.1 ∉ names ∧ zw.1 ∉ names then some (sepCode x yz.1 zw.1 zw.2) else none
    else none
  | 4 => if distinctNames k [x, fields.2] then some (nulCode x fields.2) else none
  | 5 => if distinctNames k [x, yz.1, zw.1, zw.2] then some (powCode x yz.1 zw.1 zw.2) else none
  | 6 =>
    if distinctNames k [x, zw.1, zw.2] && distinctNames k [yz.1, zw.1, zw.2] then
      some (pairCode x yz.1 zw.1 zw.2)
    else none
  | 7 => if distinctNames k [x, yz.1, zw.1, zw.2] then some (unionCode x yz.1 zw.1 zw.2) else none
  | 8 => if distinctNames k [x, yz.1, yz.2] then some (regCode x yz.1 yz.2) else none
  | 9 => if distinctNames k [x, yz.1, zw.1, zw.2] then some (infCode x yz.1 zw.1 zw.2) else none
  | _ => none

/-- Decode the assignment at arbitrary name count and scope, checking both its
length and every present index. -/
def decodeRawAssignment (scope count code : Nat) : Option (List (Option Nat)) :=
  (Encodable.decode (α := List (Option Nat)) code).filter fun images =>
    (images.length == count) && images.all (fun x => x.all (fun i => decide (i < scope)))

/-- Check the choice variable and substitute it into the native choice body. -/
def choiceGoalCode (scope index : Nat) : Option Nat :=
  if index < scope then substCode [index] (encodeFormula ZFC.choiceBody) else none

/-- Validate one raw axiom payload and return its exact scoped goal code. -/
def axiomGoalCode (scope code : Nat) : Option Nat :=
  let payload := code / 32
  match code % 32 with
  | 1 =>
    let fields := payload.unpair
    let certificates := fields.2.unpair
    (namedSchemaCode fields.1 certificates.1).bind fun named =>
      (decodeRawAssignment scope fields.1 certificates.2).bind fun images =>
        (summarizeNamed images named).bind Prod.snd
  | 2 => choiceGoalCode scope payload
  | _ => none

/-- Accept the leaf when its computed formula agrees with the requested goal. -/
def checkAxiomCode (scope code goal : Nat) : Bool :=
  axiomGoalCode scope code == some goal

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
