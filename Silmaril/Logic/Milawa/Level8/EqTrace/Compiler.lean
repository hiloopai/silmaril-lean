module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Witness
public import Silmaril.Logic.Milawa.Level8.EqTrace.Validation

@[expose] public section

namespace Silmaril.Milawa.Level8.EqTrace

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

/-- The local compilation inputs are indexed by the source child order. -/
inductive Children (box : Hypbox) : List Endpoints → Type where
  | nil : Children box []
  | cons {ends : Endpoints} {rest : List Endpoints} :
      Recipe (ends.formula box) → Children box rest → Children box (ends :: rest)

def selectedRecipe (box : Hypbox) (ends : Endpoints) (method : Method)
    (choice : OrderedHypothesis) (selected : selectHypothesis method ends box = some choice) :
    Recipe (ends.formula box) :=
  let ⟨hb, he⟩ := ordered_hypothesis_spec selected
  let eqn : some choice.common = box.formula := choice.formula_eq.symm.trans (congrArg _ hb)
  cast (congrArg Recipe (show _ = ends.formula box by
    change under (some choice.common) _ = under box.formula _
    rw [eqn, he])) choice.recipe

def promote (common : Option Formula) (a b : Term) (fromMode toMode : Bool)
    (ok : (toMode || !fromMode) = true) (p : Recipe (under common (relation fromMode a b))) :
    Recipe (under common (relation toMode a b)) :=
  match fromMode, toMode with
  | false, false | true, true => p
  | false, true => liftEqual common a b p
  | true, false => False.elim (by contradiction)

def Transitivity.orientFirst (method : Transitivity) (common : Option Formula)
    (first second : Endpoints) (mode : Bool)
    (p : Recipe (under common (relation mode first.lhs first.rhs))) :
    Recipe (under common (relation mode (method.chain first second).1.lhs
      (method.chain first second).1.rhs)) :=
  match method with
  | .trans1 | .trans3 => p
  | .trans2 => swapRelation common mode first.lhs first.rhs p

def Transitivity.orientSecond (method : Transitivity) (common : Option Formula)
    (first second : Endpoints) (mode : Bool)
    (p : Recipe (under common (relation mode second.lhs second.rhs))) :
    Recipe (under common (relation mode (method.chain first second).2.lhs
      (method.chain first second).2.rhs)) :=
  match method with
  | .trans1 | .trans2 => p
  | .trans3 => swapRelation common mode second.lhs second.rhs p

def Transitivity.recipe (method : Transitivity) (box : Hypbox) (ends first second : Endpoints)
    (guard : method.guard ends first second = true)
    (p : Recipe (first.formula box)) (q : Recipe (second.formula box)) :
    Recipe (ends.formula box) :=
  let ⟨hl, hm, hr, hmode₁, hmode₂⟩ := method.guard_spec guard
  let common := box.formula
  let mode := ends.iffp
  let ab := (method.chain first second).1
  let bc := (method.chain first second).2
  let firstP := method.orientFirst common first second mode
    (promote common first.lhs first.rhs first.iffp mode hmode₁ p)
  let secondP := method.orientSecond common first second mode
    (promote common second.lhs second.rhs second.iffp mode hmode₂ q)
  let joined : Recipe (under common (relation mode ab.rhs bc.rhs)) := hm.symm ▸ secondP
  cast (congrArg Recipe (show under common (relation mode ab.lhs bc.rhs) = ends.formula box by
    rw [Endpoints.formula, hl, hr]))
    (transRelation common mode ab.lhs ab.rhs bc.rhs firstP joined)

def weakeningRecipe (box : Hypbox) (ends child : Endpoints)
    (guard : weakeningGuard ends child = true) (p : Recipe (child.formula box)) :
    Recipe (ends.formula box) :=
  let spec : (ends.iffp = true ∧ ends.lhs = child.lhs) ∧ ends.rhs = child.rhs := by
    simpa only [weakeningGuard, Bool.and_eq_true, beq_iff_eq] using guard
  let promoted := promote box.formula child.lhs child.rhs child.iffp ends.iffp
    (by simp [spec.1.1]) p
  cast (congrArg Recipe (show _ = ends.formula box by
    rw [Endpoints.formula, spec.1.2, spec.2])) promoted

/-- Compile one node from its ordered child recipes. Shape and endpoint
checks are the same as the validator. -/
def compileStep (box : Hypbox) (ends : Endpoints) (method : Method) :
    {children : List Endpoints} → Children box children → Option (Recipe (ends.formula box))
  | _, .nil =>
    match h : selectHypothesis method ends box with
    | some choice => some (selectedRecipe box ends method choice h)
    | none => none
  | _, @Children.cons _ first _ p rest =>
    match rest with
    | .nil =>
      match method with
      | .weakening =>
        if h : weakeningGuard ends first = true then some (weakeningRecipe box ends first h p)
        else none
      | _ => none
    | @Children.cons _ second _ q after =>
      match after with
      | .nil =>
        let trans := match method with
          | .trans1 => some Transitivity.trans1
          | .trans2 => some Transitivity.trans2
          | .trans3 => some Transitivity.trans3
          | _ => none
        trans.bind fun step =>
          if h : step.guard ends first second = true then some (step.recipe box ends first second h p q)
          else none
      | .cons .. => none

mutual
  def compileTree (box : Hypbox) (tree : Tree) : Option (Recipe (tree.ends.formula box)) :=
    match tree with
    | .node method ends children => do
      let proofs ← compileForest box children
      compileStep box ends method proofs

  def compileForest (box : Hypbox) (trees : List Tree) :
      Option (Children box (trees.map Tree.ends)) :=
    match trees with
    | [] => some .nil
    | child :: rest => do
      let proof ← compileTree box child
      let proofs ← compileForest box rest
      return .cons proof proofs
end

/-- The source validator is independent of Level 1 construction and fact
lookup. Preparation runs it before compiling the recipe. -/
def prepare (ctx : Context) (box : Hypbox) (tree : Tree) :
    Option (Recipe (tree.ends.formula box)) :=
  if sourceGuard ctx box tree then compileTree box tree else none

def lower (ctx : Context) (box : Hypbox) (tree : Tree) : Option Level1.Appeal := do
  let recipe ← prepare ctx box tree
  if recipe.inputsOk ctx then some recipe.appeal else none

def constantRefutation (ends : Endpoints) :
    Option (Recipe (∼(relation ends.iffp ends.lhs ends.rhs))) :=
  match ends with
  | ⟨lhs, rhs, true⟩ =>
    if h : lhs = nilTerm ∧ rhs = truthTerm then
      some (h.1.symm ▸ h.2.symm ▸ .theoremLeaf (∼(relation true nilTerm truthTerm)))
    else none
  | ⟨.quote a, .quote b, false⟩ =>
    if h : (a == b) = false then
      let evaluated : Recipe (.pequal (relationTerm false (.quote a) (.quote b)) nilTerm) :=
        cast (congrArg Recipe (by simp [baseEqualFormula, Object.bool, h, relationTerm, relationName, nilTerm])) (.baseEqual a b)
      some (notTruthFromNil (relationTerm false (.quote a) (.quote b)) evaluated)
    else none
  | _ => none

def complementaryRefutation (ends : Endpoints) :
    Option (Recipe (∼(relation ends.iffp ends.lhs ends.rhs))) :=
  match h : negative? ends.rhs with
  | some (kind, guts) =>
    if same : guts = ends.lhs then
      let exactTerm : kind.term ends.lhs = ends.rhs := same ▸ negative_term h
      some (exactTerm ▸ complementRefutation ends.iffp ends.lhs kind)
    else none
  | none => none

def refutation (ends : Endpoints) : Option (Recipe (∼(relation ends.iffp ends.lhs ends.rhs))) :=
  match constantRefutation ends with
  | some proof => some proof
  | none => complementaryRefutation ends

/-- Given a compiled relation, build a proof of the exact ordered hypbox. -/
def refuteRelation (box : Hypbox) (ends : Endpoints) (p : Recipe (ends.formula box)) :
    Option ((goal : Formula) × Recipe goal) := do
  let refuted ← refutation ends
  match h : box.formula with
  | none => none
  | some goal =>
    let hp : Recipe (goal ⋎ relation ends.iffp ends.lhs ends.rhs) :=
      cast (congrArg Recipe (by simp only [Endpoints.formula, h, under])) p
    some ⟨goal, closeContradiction goal ends hp refuted⟩

def prepareContradiction (ctx : Context) (box : Hypbox) (tree : Tree) :
    Option ((goal : Formula) × Recipe goal) := do
  let recipe ← prepare ctx box tree
  refuteRelation box tree.ends recipe

def lowerContradiction (ctx : Context) (box : Hypbox) (tree : Tree) :
    Option Level1.Appeal := do
  let ⟨_, recipe⟩ ← prepareContradiction ctx box tree
  if recipe.inputsOk ctx then some recipe.appeal else none

end Silmaril.Milawa.Level8.EqTrace
