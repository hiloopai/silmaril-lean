module

public import Silmaril.ProofFormats.ACL2.BinaryAppend.Defs
public import Silmaril.ProofFormats.ACL2.TrueListp.Defs
public import Silmaril.Logic.ACL2.Recursive.Institution.Thms
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Silmaril.ProofFormats.ACL2.AppendToNil

open CategoryTheory Silmaril.Logic.ACL2 Silmaril.ProofFormats.ACL2
open Silmaril.Logic.ACL2.Recursive

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def trueText : String := include_str "../../../../corpus/acl2/true-listp/acl2-8.7.sexp"
def appendText : String := include_str "../../../../corpus/acl2/binary-append/acl2-8.7.sexp"

def trueSource : TrueListp.Export := (TrueListp.read trueText).get (by decide)
def appendSource : BinaryAppend.Export := (BinaryAppend.read appendText).get (by decide)
def trueLowered : TrueListp.Lowered trueSource := (TrueListp.lower trueSource).get (by decide)
def appendLowered : BinaryAppend.Lowered appendSource := (BinaryAppend.lower appendSource).get (by decide)

def trueBlock : Block Signature.empty := trueLowered.block
def trueSelf : trueBlock.members.Symbol 1 := ⟨TrueListp.functionName, by decide⟩

def mapOld {S T R : Signature} (f : S ⟶ T) {n : Nat} : Body S R n → Body T R n
  | .base t => .base (t.map f)
  | .call g args => .call g (fun i => (args i).map f)
  | .apply t args => .apply (t.map f) (fun i => mapOld f (args i))
  | .ite test yes no => .ite (test.map f) (mapOld f yes) (mapOld f no)

def fromEmpty (S : Signature) : Signature.empty ⟶ S :=
  ⟨fun h => nomatch h⟩

def appendBlock : Block trueBlock.signature where
  members := appendSource.definition.members
  fresh := by
    intro name k h
    change (if name = BinaryAppend.functionName then some 2 else none) = some k at h
    split at h
    · rename_i same
      subst name
      rfl
    · contradiction
  body f := mapOld (fromEmpty _) ((appendSource.definition.block appendLowered.body).body f)

def appendSelf : appendBlock.members.Symbol 2 := ⟨BinaryAppend.functionName, by decide⟩
def trueSymbol : appendBlock.signature.Symbol 1 := appendBlock.inclusion.symbol (trueBlock.symbol trueSelf)
def appendSymbol : appendBlock.signature.Symbol 2 := appendBlock.symbol appendSelf

theorem checkedNames :
    trueSymbol.val = ⟨"ACL2", "TRUE-LISTP"⟩ ∧ appendSymbol.val = ⟨"ACL2", "BINARY-APPEND"⟩ :=
  ⟨rfl, rfl⟩

def trueCert : BlockCertificate trueBlock := fun _ => .ite (.cdr 0) .base
def appendCert : BlockCertificate appendBlock := fun _ => .ite (.apply [.base, .cdr 0]) .base

def trueArgument : MeasureArgument trueBlock.members := trueLowered.measureArgument
def appendArgument : MeasureArgument appendBlock.members :=
  appendSource.definition.measureArgument appendLowered.measured

theorem trueAccepted : trueCert.Accepted trueBlock trueArgument := by
  intro k f
  have h : 1 = k := trueSource.memberArity f
  subst k
  rfl

theorem appendAccepted : appendCert.Accepted appendBlock appendArgument := by
  intro k f
  have h : 2 = k := appendSource.definition.memberArity f
  subst k
  rfl

theorem trueFresh : trueBlock.TheoremNamesFresh World.initial := fun _ => rfl
def trueWorld : World := trueBlock.extendWorld World.initial trueFresh
theorem appendFresh : appendBlock.TheoremNamesFresh trueWorld := fun _ => rfl
def world : World := appendBlock.extendWorld trueWorld appendFresh

def initialModel (P : Primitives) : Model Signature.empty :=
  ⟨P, fun f => nomatch f.property⟩

variable {P : Primitives}

theorem trueTerminates (size : CdrSize P) :
    trueBlock.Terminates (initialModel P) (size.rank trueArgument) :=
  BlockCertificate.terminates (M := initialModel P) size trueArgument trueCert trueAccepted

def trueModel (size : CdrSize P) : Model trueBlock.signature :=
  trueBlock.model (initialModel P) _ (trueTerminates size)

theorem appendTerminates (size : CdrSize P) :
    appendBlock.Terminates (trueModel size) (size.rank appendArgument) :=
  BlockCertificate.terminates (M := trueModel size) size appendArgument appendCert appendAccepted

/-- Interpret the source-derived equations by the two certified recursions on a given carrier. -/
def admittedModel (size : CdrSize P) : Model world.signature :=
  appendBlock.model (trueModel size) _ (appendTerminates size)

def oldPredicate : Term trueBlock.signature 1 :=
  .app (trueBlock.symbol trueSelf) ![.var 0]

def appendTerm : Term world.signature 1 := .app appendSymbol ![.var 0, .nil]

def target : Sentence world.signature :=
  ⟨1, (oldPredicate.map appendBlock.inclusion).implies (.equal appendTerm (.var 0))⟩

open Silmaril.Formats.CommonLisp Silmaril.ProofFormats.ACL2.TranslatedSource

def acl2 (symbol : String) : Datum := .atom (.qualified "ACL2" symbol true)
def cl (symbol : String) : Datum := .atom (.qualified "COMMON-LISP" symbol true)
def form (fields : List Datum) : Datum := fields.foldr .cons .nil

def exportText : String := include_str "../../../../corpus/acl2/append-to-nil/acl2-8.7.sexp"

def impliesDeclaration : Datum := form
  [acl2 "IMPLIES", .atom (.rational 2), form [acl2 "P", acl2 "Q"],
    form [cl "IF", acl2 "P", form [cl "IF", acl2 "Q",
      form [cl "QUOTE", cl "T"], form [cl "QUOTE", cl "NIL"]], form [cl "QUOTE", cl "T"]]]

def carCdrTheorem : Datum :=
  let x := acl2 "X"
  form [acl2 "CAR-CDR-ELIM", form [acl2 "IMPLIES", form [cl "CONSP", x],
    form [cl "EQUAL", form [cl "CONS", form [cl "CAR", x], form [cl "CDR", x]], x]]]

def projectionCase (test : Datum) (calls : List Datum) : Datum :=
  form (acl2 "TESTS-AND-CALLS" :: form [test] :: calls)

def trueProjection : Datum :=
  let x := acl2 "X"
  let test := form [cl "CONSP", x]
  form [acl2 "TRUE-LISTP", form
    [projectionCase test [form [acl2 "TRUE-LISTP", form [cl "CDR", x]]],
     projectionCase (form [cl "NOT", test]) []]]

def appendProjection (descend : Datum) (negative : Bool) : Datum :=
  let x := acl2 "X"
  let test := form [cl "ENDP", x]
  let call := form [acl2 "BINARY-APPEND", descend, acl2 "Y"]
  form [acl2 "BINARY-APPEND", form
    [projectionCase test [], projectionCase (if negative then form [cl "NOT", test] else test) [call]]]

def targetRecord (predicate constant : Datum) : Datum :=
  let x := acl2 "X"
  form [acl2 "APPEND-TO-NIL", form [acl2 "IMPLIES", form [predicate, x],
    form [cl "EQUAL", form [acl2 "BINARY-APPEND", x, form [cl "QUOTE", constant]], x]]]

/-- This intake recognizes the pinned theorem profile and resolves both user calls at their arity.
It does not consume or reconstruct a native ACL2 proof. -/
def theoremName : Name := ⟨"ACL2", "APPEND-TO-NIL"⟩

def checkTarget (event : Datum) : Option (Sentence world.signature) := do
  let [theoremName, implication] ← properList event | none
  let [implies, hyp, equation] ← properList implication | none
  let [predicate, hypVar] ← properList hyp | none
  let [equal, call, rhsVar] ← properList equation | none
  let [append, first, second] ← properList call | none
  guard (theoremName = acl2 "APPEND-TO-NIL" ∧ implies = acl2 "IMPLIES" ∧
    equal = cl "EQUAL" ∧ hypVar = acl2 "X" ∧ first = hypVar ∧ rhsVar = hypVar ∧
    second = form [cl "QUOTE", cl "NIL"])
  let listp ← world.signature.resolve (← readName predicate) 1
  let join ← world.signature.resolve (← readName append) 2
  guard (listp.val = trueSymbol.val ∧ join.val = appendSymbol.val)
  return ⟨1, (Term.app listp (fun _ => .var 0)).implies
    (.equal (.app join ![.var 0, .nil]) (.var 0))⟩

def checkProjection (actualTrue actualAppend : Datum) : Bool :=
  decide (actualTrue = trueProjection ∧
    actualAppend = appendProjection (form [cl "CDR", acl2 "X"]) true)

def pinnedTarget (text : String) : Option (Sentence world.signature) := do
  let [.atom (.string "bc6f4f49e81a0711214a8d91f0d06e0e084d2204"),
    event, helper, reconstruct, trueMachine, appendMachine] ← parse? text >>= properList | none
  guard (helper = impliesDeclaration ∧ reconstruct = carCdrTheorem)
  guard (checkProjection trueMachine appendMachine)
  checkTarget event

def exportedTarget : Sentence world.signature :=
  (pinnedTarget exportText).get (by decide)

end Silmaril.ProofFormats.ACL2.AppendToNil
