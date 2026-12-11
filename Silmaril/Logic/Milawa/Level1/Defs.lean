module

public import Silmaril.Logic.Milawa.Defs

/-! The typed Level 1 checker from the standalone Milawa dispatcher in ACL2 8.7.
Source correspondence and the object-domain boundaries are in `docs/projects/logic/milawa-level1.md`. -/

@[expose] public section

namespace Silmaril.Milawa

universe u

namespace Object

def bool (b : Bool) : Object := if b then .truth else .nil

def isCons : Object → Bool
  | .cons .. => true
  | _ => false

def car : Object → Object
  | .cons x _ => x
  | _ => .nil

def cdr : Object → Object
  | .cons _ y => y
  | _ => .nil

def isSymbol : Object → Bool
  | .symbol _ => true
  | _ => false

def symbolName : Object → String
  | .symbol name => name
  | _ => "NIL"

def isNat : Object → Bool
  | .nat _ => true
  | _ => false

def natFix : Object → Nat
  | .nat n => n
  | _ => 0

end Object

namespace Level1

/-- Standalone base evaluation on quoted objects. The source runtime errors
on addition at or above 2^30. That case produces no checked formula here. -/
def baseEval : String → List Object → Option Object
  | "IF", [x, y, z] => some (if x = .nil then z else y)
  | "EQUAL", [x, y] => some (Object.bool (x == y))
  | "CONSP", [x] => some (Object.bool x.isCons)
  | "CONS", [x, y] => some (.cons x y)
  | "CAR", [x] => some x.car
  | "CDR", [x] => some x.cdr
  | "SYMBOLP", [x] => some (Object.bool x.isSymbol)
  | "SYMBOL-<", [x, y] =>
    some (Object.bool (List.lex x.symbolName.toList y.symbolName.toList
      (fun a b => decide (a.toNat < b.toNat))))
  | "NATP", [x] => some (Object.bool x.isNat)
  | "<", [x, y] => some (Object.bool (decide (x.natFix < y.natFix)))
  | "+", [x, y] =>
    let sum := x.natFix + y.natFix
    if sum < 1073741824 then some (.nat sum) else none
  | "-", [x, y] => some (.nat (x.natFix - y.natFix))
  | _, _ => none

def OrdinalLt (interpret : Interpretation) (x y : Object) : Prop :=
  interpret "ORDP" [x] = .truth ∧ interpret "ORDP" [y] = .truth ∧
    interpret "ORD<" [x, y] = .truth

/-- The semantic primitives required by `base-eval` and `induction`. -/
structure Compatible (interpret : Interpretation) : Prop where
  base : ∀ name values result, baseEval name values = some result → interpret name values = result
  ordinal : WellFounded (OrdinalLt interpret)

inductive Method where
  | axiom | theorem | propositionalSchema | functionalEquality | betaReduction
  | expansion | contraction | associativity | cut | instantiation | induction | baseEval
  | unsupported (name : String)
  deriving DecidableEq, Repr

def Method.ofName : String → Method
  | "AXIOM" => .axiom
  | "THEOREM" => .theorem
  | "PROPOSITIONAL-SCHEMA" => .propositionalSchema
  | "FUNCTIONAL-EQUALITY" => .functionalEquality
  | "BETA-REDUCTION" => .betaReduction
  | "EXPANSION" => .expansion
  | "CONTRACTION" => .contraction
  | "ASSOCIATIVITY" => .associativity
  | "CUT" => .cut
  | "INSTANTIATION" => .instantiation
  | "INDUCTION" => .induction
  | "BASE-EVAL" => .baseEval
  | name => .unsupported name

/-- Each induction case pairs its test formula with a row of substitutions.
Pairing represents the source condition that the two lists have equal lengths. -/
abbrev InductionCases := List (Formula × List Substitution)

inductive Extras where
  | none
  | substitution (bindings : Substitution)
  | induction (measure : Term) (cases : InductionCases)
  | malformed
  deriving Repr

inductive Appeal where
  | node (method : Method) (claim : Formula) (children : List Appeal) (extras : Extras)
  deriving Repr

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

/-- A nonempty, right-associated disjunction. A singleton returns its member. -/
def disjoin (head : Formula) : List Formula → Formula
  | [] => head
  | next :: tail => .por head (disjoin next tail)

def basisStep (f : Formula) (cases : InductionCases) : Formula :=
  disjoin f (cases.map Prod.fst)

def inductionStep (f q : Formula) (sigmas : List Substitution) : Formula :=
  disjoin f (.pnot q :: sigmas.map (fun sigma => (Formula.pnot f).substitute sigma))

def ordinalStep (measure : Term) : Formula :=
  .pequal (.call "ORDP" (.cons measure .nil)) (.quote .truth)

def measureStep (measure : Term) (q : Formula) (sigma : Substitution) : Formula :=
  .por (.pnot q) (.pequal
    (.call "ORD<" (.cons (measure.substitute sigma) (.cons measure .nil))) (.quote .truth))

def inductionOk (f : Formula) (premises : List Formula)
    (measure : Term) (cases : InductionCases) : Bool :=
  measure.syntaxOk && cases.all (fun (q, sigmas) => q.syntaxOk && sigmas.all substitutionOk) &&
    decide (basisStep f cases ∈ premises ∧
      (∀ row ∈ cases, inductionStep f row.1 row.2 ∈ premises) ∧
      ordinalStep measure ∈ premises ∧
      (∀ row ∈ cases, ∀ sigma ∈ row.2, measureStep measure row.1 sigma ∈ premises))

/-- Match the chain of negative equalities and compare the accumulated arguments
at the final equality of two calls to the same named function. -/
def functionalEqualityOk (left right : List Term) : Formula → Bool
  | .pequal (.call f args) (.call g args') =>
    decide (f = g ∧ args.toList = left.reverse ∧ args'.toList = right.reverse)
  | .por (.pnot (.pequal lhs rhs)) rest =>
    functionalEqualityOk (lhs :: left) (rhs :: right) rest
  | _ => false

/-- Check the guard of the selected rule. The syntax guard represents the
conclusion part of the source appeal recognizer. The tree checker checks
all children, including unused induction premises. -/
def step (ctx : Context) (method : Method) (result : Formula)
    (premises : List Formula) (extras : Extras) : Bool :=
  result.syntaxOk &&
  match method, result, premises, extras with
  | .axiom, f, [], .none => f.wellFormed ctx.hasArity && decide (f ∈ ctx.axioms)
  | .theorem, f, [], .none => f.wellFormed ctx.hasArity && decide (f ∈ ctx.theorems)
  | .propositionalSchema, .por (.pnot a) b, [], .none =>
    b.wellFormed ctx.hasArity && decide (a = b)
  | .functionalEquality, f, [], .none => functionalEqualityOk [] [] f && f.wellFormed ctx.hasArity
  | .betaReduction, .pequal (.lambda formals body actuals) rhs, [], .none =>
    result.wellFormed ctx.hasArity && decide (body.substitute (formals.zip actuals.toList) = rhs)
  | .expansion, .por a b, [p], .none => a.wellFormed ctx.hasArity && decide (b = p)
  | .contraction, f, [.por a b], .none => decide (a = f ∧ b = f)
  | .associativity, .por (.por a b) c, [.por x (.por y z)], .none =>
    decide (a = x ∧ b = y ∧ c = z)
  | .cut, .por b c, [.por a x, .por (.pnot a') y], .none =>
    decide (a = a' ∧ b = x ∧ c = y)
  | .instantiation, f, [p], .none =>
    f.wellFormed ctx.hasArity && decide (p.substitute [] = f)
  | .instantiation, f, [p], .substitution sigma =>
    f.wellFormed ctx.hasArity && substitutionOk sigma && decide (p.substitute sigma = f)
  | .induction, f, ps, .induction measure cases => inductionOk f ps measure cases
  | .baseEval, .pequal (.call name args) (.quote result), [], .none =>
    (Term.call name args).wellFormed ctx.hasArity (fun _ => true) &&
      decide ((args.quoted >>= baseEval name) = some result)
  | _, _, _, _ => false

mutual
  def Appeal.checkTree (ctx : Context) : Appeal → Bool
    | .node method claim children extras =>
      step ctx method claim (children.map Appeal.claim) extras && checkForest ctx children

  def Appeal.checkForest (ctx : Context) : List Appeal → Bool
    | [] => true
    | proof :: proofs => proof.checkTree ctx && checkForest ctx proofs
end

def level : Level Appeal where
  check ctx appeal := if appeal.checkTree ctx then some appeal.claim else none

/-- The inductive closure of local syntactic steps in a fixed context. -/
inductive Derives (ctx : Context) : Formula → Prop where
  | step {method : Method} {claim : Formula} {premises : List Formula} {extras : Extras} :
      Level1.step ctx method claim premises extras = true →
      (∀ f ∈ premises, Derives ctx f) →
      Derives ctx claim

end Level1

/-- The proof obligation of a level is contextual derivability of every checked
conclusion, regardless of the input representation. -/
def Level.Contract {Input : Type u} (level : Level Input) : Prop :=
  ∀ {ctx input conclusion}, level.Accepts ctx input conclusion → Level1.Derives ctx conclusion

end Silmaril.Milawa
