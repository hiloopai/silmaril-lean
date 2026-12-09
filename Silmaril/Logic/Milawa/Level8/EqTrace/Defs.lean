module

public import Silmaril.Logic.Milawa.Level8.Hypbox.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.EqTrace

def objectSize : Object → Nat
  | .nat n => n
  | .symbol _ => 1
  | .cons head tail => 1 + objectSize head + objectSize tail

def objectCompare : Object → Object → Ordering
  | .nat x, .nat y => compare x y
  | .nat _, _ => .lt
  | _, .nat _ => .gt
  | .symbol x, .symbol y => compare x y
  | .symbol _, .cons .. => .lt
  | .cons .., .symbol _ => .gt
  | .cons x xs, .cons y ys => (objectCompare x y).then (objectCompare xs ys)

def objectList (xs : List Object) : Object := xs.foldr Object.cons .nil

mutual
  def termObject : Term → Object
    | .var x => .symbol x
    | .quote x => objectList [.symbol "QUOTE", x]
    | .call f args => .cons (.symbol f) (argumentsObject args)
    | .lambda xs body args =>
      .cons (objectList [.symbol "LAMBDA", objectList (xs.map Object.symbol), termObject body])
        (argumentsObject args)

  def argumentsObject : Arguments → Object
    | .nil => .nil
    | .cons a as => .cons (termObject a) (argumentsObject as)
end

mutual
  def termCounts : Term → Nat × Nat × Nat
    | .var _ => (1, 0, 0)
    | .quote value => (0, 0, objectSize value)
    | .call _ args | .lambda _ _ args =>
      let (vars, calls, constants) := argumentsCounts args
      (vars, calls + 1, constants)

  def argumentsCounts : Arguments → Nat × Nat × Nat
    | .nil => (0, 0, 0)
    | .cons head tail =>
      let (vars, calls, constants) := termCounts head
      let (tailVars, tailCalls, tailConstants) := argumentsCounts tail
      (vars + tailVars, calls + tailCalls, constants + tailConstants)
end

/-- The pinned term order on the Level 1 object domain. Lambda bodies only
participate in the final object comparison. -/
def termCompare (a b : Term) : Ordering :=
  let (av, af, ac) := termCounts a
  let (bv, bf, bc) := termCounts b
  (compare av bv).then
    ((compare af bf).then ((compare ac bc).then (objectCompare (termObject a) (termObject b))))

def termLess (a b : Term) : Bool := termCompare a b == .lt

def relationName (iffp : Bool) : String := if iffp then "IFF" else "EQUAL"

def notTerm (term : Term) : Term := .call "NOT" (.cons term .nil)

def negativeIf (term : Term) : Term :=
  .call "IF" (.cons term (.cons nilTerm (.cons truthTerm .nil)))

inductive NegativeEncoding where
  | notCall | ifCall | equalLeft | equalRight | iffLeft | iffRight
  deriving DecidableEq, Repr

def NegativeEncoding.term (encoding : NegativeEncoding) (guts : Term) : Term :=
  match encoding with
  | .notCall => notTerm guts
  | .ifCall => negativeIf guts
  | .equalLeft => binary "EQUAL" nilTerm guts
  | .equalRight => binary "EQUAL" guts nilTerm
  | .iffLeft => binary "IFF" nilTerm guts
  | .iffRight => binary "IFF" guts nilTerm

def negativeBinary (left right : NegativeEncoding) (a b : Term) :
    Option (NegativeEncoding × Term) :=
  if a == nilTerm then some (left, b)
  else if b == nilTerm then some (right, a)
  else none

/-- The pinned negative-term recognizer and guts projection. NIL on the
left takes precedence when both arguments are NIL. -/
def negative? : Term → Option (NegativeEncoding × Term)
  | .call "NOT" (.cons guts .nil) => some (.notCall, guts)
  | .call "IF" (.cons guts (.cons yes (.cons no .nil))) =>
    if yes == nilTerm && no == truthTerm then some (.ifCall, guts) else none
  | .call "EQUAL" (.cons a (.cons b .nil)) => negativeBinary .equalLeft .equalRight a b
  | .call "IFF" (.cons a (.cons b .nil)) => negativeBinary .iffLeft .iffRight a b
  | _ => none

structure Endpoints where
  lhs : Term
  rhs : Term
  iffp : Bool
  deriving DecidableEq, Repr

def Endpoints.formula (ends : Endpoints) (box : Hypbox) : Formula :=
  under box.formula (relation ends.iffp ends.lhs ends.rhs)

def Endpoints.guard (ends : Endpoints) (ctx : Context) : Bool :=
  termAtbl ctx ends.lhs && termAtbl ctx ends.rhs && termLess ends.lhs ends.rhs

inductive Method where
  | primary | secondary | directIff | negativeIff | trans1 | trans2 | trans3 | weakening
  deriving DecidableEq, Repr

/-- Decoded EqTrace. The hypbox is supplied once for the entire tree. -/
inductive Tree where
  | node (method : Method) (ends : Endpoints) (children : List Tree)
  deriving Repr

def Tree.ends : Tree → Endpoints
  | .node _ ends _ => ends

/-- A hypothesis recipe remembers the original operand order and the
source's selected orientation. -/
inductive Leaf where
  | direct (iffp : Bool) (a b : Term) (encoding : NegativeEncoding) (reverse : Bool)
  | secondary (term : Term) (reverse : Bool)
  | negativeIff (guts : Term) (encoding : NegativeEncoding) (reverse : Bool)
  deriving Repr

def Leaf.hypothesis : Leaf → Term
  | .direct iffp a b encoding _ => encoding.term (binary (relationName iffp) a b)
  | .secondary term _ => term
  | .negativeIff guts encoding _ => encoding.term guts

def orient (reverse iffp : Bool) (a b : Term) : Endpoints :=
  if reverse then ⟨b, a, iffp⟩ else ⟨a, b, iffp⟩

def Leaf.ends : Leaf → Endpoints
  | .direct iffp a b _ reverse => orient reverse iffp a b
  | .secondary term reverse => orient reverse false term nilTerm
  | .negativeIff guts _ reverse => orient reverse true guts truthTerm

def direct? (iffp : Bool) (term : Term) : Option Leaf := do
  let (encoding, guts) ← negative? term
  match guts with
  | .call name (.cons a (.cons b .nil)) =>
    if name == relationName iffp then
      if termLess a b then some (.direct iffp a b encoding false)
      else if termLess b a then some (.direct iffp a b encoding true)
      else none
    else none
  | _ => none

def nonNilQuote : Term → Bool
  | .quote value => value != .nil
  | _ => false

/-- Run the exact source leaf producer with OKP set to T, as in each
FIND-NHYP function. -/
def leafFor (method : Method) (term : Term) : Option Leaf :=
  match method with
  | .primary => direct? false term
  | .secondary =>
    if term == nilTerm then none else some (.secondary term (termLess nilTerm term))
  | .directIff => direct? true term
  | .negativeIff => do
    let (encoding, guts) ← negative? term
    if nonNilQuote guts then none
    else some (.negativeIff guts encoding (termLess truthTerm guts))
  | _ => none

/-- The selected hypothesis together with its position in the original
clause. The constructor order retains duplicate hypotheses. -/
inductive Selection where
  | here (leaf : Leaf) (tail : List Term)
  | there (head : Term) (next : Selection)
  deriving Repr

def Selection.terms : Selection → List Term
  | .here leaf tail => leaf.hypothesis :: tail
  | .there head next => head :: next.terms

/-- The selected clause is nonempty by construction. -/
def Selection.disjunction : Selection → Formula
  | .here leaf tail => Level1.disjoin (literal leaf.hypothesis) (tail.map literal)
  | .there head next => .por (literal head) next.disjunction

def Selection.leaf : Selection → Leaf
  | .here leaf _ => leaf
  | .there _ next => next.leaf

def select (method : Method) (ends : Endpoints) : List Term → Option Selection
  | [] => none
  | head :: tail =>
    match (leafFor method head).filter (fun leaf => leaf.ends == ends) with
    | some leaf => some (.here leaf tail)
    | none => (select method ends tail).map (.there head)

inductive OrderedHypothesis where
  | left (selected : Selection) (right : List Term)
  | right (left : List Term) (selected : Selection)
  deriving Repr

def OrderedHypothesis.box : OrderedHypothesis → Hypbox
  | .left selected other => ⟨selected.terms, other⟩
  | .right other selected => ⟨other, selected.terms⟩

def OrderedHypothesis.common : OrderedHypothesis → Formula
  | .left sel [] | .right [] sel => sel.disjunction
  | .left sel (head :: tail) =>
    .por sel.disjunction (Level1.disjoin (literal head) (tail.map literal))
  | .right (head :: tail) sel =>
    .por (Level1.disjoin (literal head) (tail.map literal)) sel.disjunction

def OrderedHypothesis.leaf : OrderedHypothesis → Leaf
  | .left selected _ | .right _ selected => selected.leaf

/-- The source tries the left clause first, then the right. Each lookup
returns the first hypothesis that reproduces the exact target. -/
def selectHypothesis (method : Method) (ends : Endpoints) (box : Hypbox) :
    Option OrderedHypothesis :=
  match select method ends box.left with
  | some selected => some (.left selected box.right)
  | none => (select method ends box.right).map (.right box.left)

inductive Transitivity where
  | trans1 | trans2 | trans3
  deriving DecidableEq, Repr

/-- Orient the two ordered children into a chain. -/
def Transitivity.chain (method : Transitivity) (first second : Endpoints) :
    Endpoints × Endpoints :=
  match method with
  | .trans1 => (first, second)
  | .trans2 => (⟨first.rhs, first.lhs, first.iffp⟩, second)
  | .trans3 => (first, ⟨second.rhs, second.lhs, second.iffp⟩)

def Transitivity.guard (method : Transitivity) (ends first second : Endpoints) : Bool :=
  let (ab, bc) := method.chain first second
  (ends.lhs == ab.lhs) && (ab.rhs == bc.lhs) && (ends.rhs == bc.rhs) &&
    (ends.iffp || (!first.iffp && !second.iffp))

def weakeningGuard (ends child : Endpoints) : Bool :=
  ends.iffp && (ends.lhs == child.lhs) && (ends.rhs == child.rhs)

def stepGuard (box : Hypbox) (method : Method) (ends : Endpoints)
    (children : List Endpoints) : Bool :=
  match method, children with
  | method, [] => (selectHypothesis method ends box).isSome
  | .trans1, [first, second] => Transitivity.trans1.guard ends first second
  | .trans2, [first, second] => Transitivity.trans2.guard ends first second
  | .trans3, [first, second] => Transitivity.trans3.guard ends first second
  | .weakening, [child] => weakeningGuard ends child
  | _, _ => false

mutual
  def Tree.guard (tree : Tree) (ctx : Context) (box : Hypbox) : Bool :=
    match tree with
    | .node method ends children =>
      ends.guard ctx && stepGuard box method ends (children.map Tree.ends) &&
        forestGuard children ctx box

  def forestGuard (trees : List Tree) (ctx : Context) (box : Hypbox) : Bool :=
    match trees with
    | [] => true
    | child :: rest => child.guard ctx box && forestGuard rest ctx box
end

/-- The typed structural, local-rule and arity checks. -/
def sourceGuard (ctx : Context) (box : Hypbox) (tree : Tree) : Bool :=
  box.atbl ctx && tree.guard ctx box

/-- The two complementary arms share a guard on the ordered RHS. -/
def complementaryGuard (ends : Endpoints) : Bool :=
  match negative? ends.rhs with
  | some (_, guts) => guts == ends.lhs
  | none => false

def constantContradictionGuard (ends : Endpoints) : Bool :=
  if ends.iffp then (ends.lhs == nilTerm) && (ends.rhs == truthTerm)
  else match ends.lhs, ends.rhs with
    | .quote a, .quote b => a != b
    | _, _ => false

def contradictionGuard (ends : Endpoints) : Bool :=
  constantContradictionGuard ends || complementaryGuard ends

end Silmaril.Milawa.Level8.EqTrace
