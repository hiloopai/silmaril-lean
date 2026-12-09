module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
public import Silmaril.Logic.Milawa.Level8.EqTrace.Recipe

@[expose] public section

namespace Silmaril.Milawa.Level8.EqTrace

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot
local infix:70 " ≐ " => Formula.pequal

local notation "x" => (Term.var "X")
local notation "y" => (Term.var "Y")
local notation "z" => (Term.var "Z")

def relationTerm (mode : Bool) : Term → Term → Term := binary (relationName mode)

def pequalReflexivity : Formula := x ≐ x
def pequalCommutativity : Formula := ∼(x ≐ y) ⋎ (y ≐ x)
def pequalTransitivity : Formula := ∼(x ≐ y) ⋎ ∼(y ≐ z) ⋎ (x ≐ z)
def notDefinition : Formula := notTerm x ≐ negativeIf x
def notTruthOrNotNil : Formula := ∼(x ≐ truthTerm) ⋎ literal x
def notWhenNil : Formula := literal x ⋎ (notTerm x ≐ truthTerm)
def iffTruthWhenNotNil : Formula := (x ≐ nilTerm) ⋎ relation true x truthTerm
def relationNilOrTruth (mode : Bool) : Formula :=
  (relationTerm mode x y ≐ nilTerm) ⋎ relation mode x y
def relationTransitivity (mode : Bool) : Formula :=
  ∼(relation mode x y) ⋎ ∼(relation mode y z) ⋎ relation mode x z
def relationSymmetry (mode : Bool) : Formula :=
  relationTerm mode x y ≐ relationTerm mode y x
def equalWhenSame : Formula := ∼(x ≐ y) ⋎ relation false x y
def equalWhenDiff : Formula := (x ≐ y) ⋎ (relationTerm false x y ≐ nilTerm)
def iffFromEqual : Formula := ∼(relation false x y) ⋎ relation true x y
def notUnequal : Formula := ∼(notTerm x ≐ x)
def iffNotNil : Formula := relationTerm true (notTerm x) x ≐ nilTerm

def reflexivity (a : Term) : Recipe (a ≐ a) :=
  .inst [("X", a)] (.axiomLeaf pequalReflexivity)

def swapPequal (common : Option Formula) (a b : Term) (p : Recipe (under common (a ≐ b))) :
    Recipe (under common (b ≐ a)) :=
  .consume common (a ≐ b) (b ≐ a) false p
    (.under common (.inst [("X", a), ("Y", b)] (.theoremLeaf pequalCommutativity)))

def transPequal (common : Option Formula) (a b c : Term)
    (ab : Recipe (under common (a ≐ b))) (bc : Recipe (under common (b ≐ c))) :
    Recipe (under common (a ≐ c)) :=
  let step := Recipe.under common
    (.inst [("X", a), ("Y", b), ("Z", c)] (.theoremLeaf pequalTransitivity))
  let last := Recipe.consume common (a ≐ b) (∼(b ≐ c) ⋎ (a ≐ c)) false ab step
  .consume common (b ≐ c) (a ≐ c) false bc last

/-- CLAUSE.THEOREM-STANDARDIZE-{EQUAL,IFF}-{NIL-X,X-NIL}. -/
def standardization (encoding : NegativeEncoding) : Formula :=
  encoding.term x ≐ notTerm x

/-- CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR for each decoded encoding. -/
def standardize (kind : NegativeEncoding) (guts : Term) :
    Recipe (kind.term guts ≐ notTerm guts) :=
  match kind with
  | .notCall => reflexivity (notTerm guts)
  | .ifCall =>
    swapPequal none (notTerm guts) (negativeIf guts)
      (.inst [("X", guts)] (.axiomLeaf notDefinition))
  | .equalLeft => .inst [("X", guts)] (.theoremLeaf (standardization .equalLeft))
  | .equalRight => .inst [("X", guts)] (.theoremLeaf (standardization .equalRight))
  | .iffLeft => .inst [("X", guts)] (.theoremLeaf (standardization .iffLeft))
  | .iffRight => .inst [("X", guts)] (.theoremLeaf (standardization .iffRight))

def swapRelation (common : Option Formula) (mode : Bool) (a b : Term)
    (premise : Recipe (under common (relation mode a b))) :
    Recipe (under common (relation mode b a)) :=
  let symmetry := Recipe.under common
    (.inst [("X", b), ("Y", a)] (.theoremLeaf (relationSymmetry mode)))
  transPequal common (relationTerm mode b a) (relationTerm mode a b) truthTerm symmetry premise

def orientRelation (common : Option Formula) (reverse mode : Bool) (a b : Term)
    (premise : Recipe (under common (relation mode a b))) :
    Recipe (under common (let ends := orient reverse mode a b; relation ends.iffp ends.lhs ends.rhs)) :=
  match reverse with
  | false => premise
  | true => swapRelation common mode a b premise

def literalFromTruth (common : Option Formula) (a : Term)
    (p : Recipe (under common (a ≐ truthTerm))) : Recipe (under common (literal a)) :=
  .consume common (a ≐ truthTerm) (literal a) false p
    (.under common (.inst [("X", a)] (.theoremLeaf notTruthOrNotNil)))

def notTruthFromNil (a : Term) (p : Recipe (a ≐ nilTerm)) : Recipe (∼(a ≐ truthTerm)) :=
  .consume none (a ≐ nilTerm) (∼(a ≐ truthTerm)) false p
    (.commute (.inst [("X", a)] (.theoremLeaf notTruthOrNotNil)))

def negativeDisjunction (kind : NegativeEncoding) (guts : Term) :
    Recipe (literal (kind.term guts) ⋎ literal guts) :=
  let common := some (literal guts)
  let negative := transPequal common (kind.term guts) (notTerm guts) truthTerm
    (.under common (standardize kind guts))
    (.inst [("X", guts)] (.theoremLeaf notWhenNil))
  .commute (literalFromTruth common (kind.term guts) negative)

def Leaf.recipe (leaf : Leaf) :
    Recipe (literal leaf.hypothesis ⋎ relation leaf.ends.iffp leaf.ends.lhs leaf.ends.rhs) :=
  match leaf with
  | .direct mode a b kind reverse =>
    let guts := relationTerm mode a b
    let common := some (literal (kind.term guts))
    let positive := Recipe.consume common (guts ≐ nilTerm) (relation mode a b) true
      (negativeDisjunction kind guts)
      (.under common (.inst [("X", a), ("Y", b)] (.theoremLeaf (relationNilOrTruth mode))))
    orientRelation common reverse mode a b positive
  | .secondary term false =>
    let common := some (literal term)
    .consume common (term ≐ nilTerm) (relation false term nilTerm) false
      (.excludedMiddle (term ≐ nilTerm))
      (.under common (.inst [("X", term), ("Y", nilTerm)] (.axiomLeaf equalWhenSame)))
  | .secondary term true =>
    let common := some (literal term)
    .consume common (nilTerm ≐ term) (relation false nilTerm term) false
      (swapPequal common term nilTerm (.excludedMiddle (term ≐ nilTerm)))
      (.under common (.inst [("X", nilTerm), ("Y", term)] (.axiomLeaf equalWhenSame)))
  | .negativeIff guts kind reverse =>
    let common := some (literal (kind.term guts))
    let positive := Recipe.consume common (guts ≐ nilTerm) (relation true guts truthTerm) true
      (negativeDisjunction kind guts)
      (.under common (.inst [("X", guts)] (.theoremLeaf iffTruthWhenNotNil)))
    orientRelation common reverse true guts truthTerm positive

def Selection.recipe (sel : Selection) :
    Recipe (sel.disjunction ⋎ relation sel.leaf.ends.iffp sel.leaf.ends.lhs sel.leaf.ends.rhs) :=
  match sel with
  | .here leaf [] => leaf.recipe
  | .here leaf (head :: tail) =>
    leaf.recipe.insert (Level1.disjoin (literal head) (tail.map literal))
  | .there head next => .associate (.expand (literal head) next.recipe)

def OrderedHypothesis.recipe (choice : OrderedHypothesis) :
    Recipe (choice.common ⋎ relation choice.leaf.ends.iffp choice.leaf.ends.lhs choice.leaf.ends.rhs) :=
  match choice with
  | .left sel [] | .right [] sel => sel.recipe
  | .left sel (head :: tail) =>
    sel.recipe.insert (Level1.disjoin (literal head) (tail.map literal))
  | .right (head :: tail) sel =>
    .associate (.expand (Level1.disjoin (literal head) (tail.map literal)) sel.recipe)

def liftEqual (common : Option Formula) (a b : Term)
    (p : Recipe (under common (relation false a b))) :
    Recipe (under common (relation true a b)) :=
  .consume common (relation false a b) (relation true a b) false p
    (.under common (.inst [("X", a), ("Y", b)] (.theoremLeaf iffFromEqual)))

def transRelation (common : Option Formula) (mode : Bool) (a b c : Term)
    (ab : Recipe (under common (relation mode a b)))
    (bc : Recipe (under common (relation mode b c))) :
    Recipe (under common (relation mode a c)) :=
  let step := Recipe.under common
    (.inst [("X", a), ("Y", b), ("Z", c)] (.theoremLeaf (relationTransitivity mode)))
  let last := Recipe.consume common (relation mode a b)
    (∼(relation mode b c) ⋎ relation mode a c) false ab step
  .consume common (relation mode b c) (relation mode a c) false bc last

def nonEqualComplement (lhs : Term) (kind : NegativeEncoding) :
    Recipe (∼(relation false lhs (kind.term lhs))) :=
  let rhs := kind.term lhs
  let swapped := swapPequal none rhs (notTerm lhs) (standardize kind lhs)
  let substitute := Recipe.consume none (notTerm lhs ≐ rhs)
    (∼(rhs ≐ lhs) ⋎ (notTerm lhs ≐ lhs)) false swapped
    (.inst [("X", notTerm lhs), ("Y", rhs), ("Z", lhs)] (.theoremLeaf pequalTransitivity))
  let unequal := Recipe.consume none (notTerm lhs ≐ lhs) (∼(rhs ≐ lhs)) true
    (.inst [("X", lhs)] (.theoremLeaf notUnequal)) (.commute substitute)
  let swapUnequal := Recipe.consume none (rhs ≐ lhs) (∼(lhs ≐ rhs)) true unequal
    (.commute (.inst [("X", lhs), ("Y", rhs)] (.theoremLeaf pequalCommutativity)))
  notTruthFromNil (relationTerm false lhs rhs)
    (.consume none (lhs ≐ rhs) (relationTerm false lhs rhs ≐ nilTerm) true swapUnequal
      (.inst [("X", lhs), ("Y", rhs)] (.axiomLeaf equalWhenDiff)))

def nonIffComplement (lhs : Term) (kind : NegativeEncoding) :
    Recipe (∼(relation true lhs (kind.term lhs))) :=
  let rhs := kind.term lhs
  let notLhs := notTerm lhs
  let lhsCondition := rhs ≐ notLhs
  let rhsCondition := lhs ≐ lhs
  let results := relationTerm true rhs lhs ≐ relationTerm true notLhs lhs
  let partialProof := Recipe.consume none lhsCondition (∼rhsCondition ⋎ results)
    false (standardize kind lhs) (.binaryCongruence "IFF" rhs notLhs lhs lhs)
  let congruence := Recipe.consume none rhsCondition results false (reflexivity lhs) partialProof
  let result := transPequal none (relationTerm true rhs lhs) (relationTerm true notLhs lhs)
    nilTerm congruence (.inst [("X", lhs)] (.theoremLeaf iffNotNil))
  notTruthFromNil (relationTerm true lhs rhs)
    (transPequal none (relationTerm true lhs rhs) (relationTerm true rhs lhs) nilTerm
      (.inst [("X", lhs), ("Y", rhs)] (.theoremLeaf (relationSymmetry true))) result)

def complementRefutation (mode : Bool) (lhs : Term) (kind : NegativeEncoding) :
    Recipe (∼(relation mode lhs (kind.term lhs))) :=
  match mode with
  | false => nonEqualComplement lhs kind
  | true => nonIffComplement lhs kind

def closeContradiction (common : Formula) (ends : Endpoints)
    (p : Recipe (common ⋎ relation ends.iffp ends.lhs ends.rhs))
    (refutation : Recipe (∼(relation ends.iffp ends.lhs ends.rhs))) : Recipe common :=
  .consume none (relation ends.iffp ends.lhs ends.rhs) common true refutation (.commute p)

end Silmaril.Milawa.Level8.EqTrace
