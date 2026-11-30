module

/-!
# Milawa Level 1

The first-order fragment of the ACL2 8.7 Milawa kernel. See
`docs/projects/milawa.md` for source locations and the supported rules.
-/

@[expose] public section

namespace Silmaril.Milawa

/-- Milawa's object universe. Lists use the symbol `NIL` as their terminator. -/
inductive Object where
  | symbol (name : String)
  | nat (value : Nat)
  | cons (car cdr : Object)
  deriving DecidableEq, Repr

def Object.nil : Object := .symbol "NIL"

def Object.ofBool (value : Bool) : Object := if value then .symbol "T" else .nil

def Object.isCons : Object → Bool
  | .cons .. => true
  | _ => false

def Object.car : Object → Object
  | .cons head _ => head
  | _ => .nil

def Object.cdr : Object → Object
  | .cons _ tail => tail
  | _ => .nil

def Object.isSymbol : Object → Bool
  | .symbol _ => true
  | _ => false

def Object.symbolName : Object → String
  | .symbol name => name
  | _ => "NIL"

def Object.isNat : Object → Bool
  | .nat _ => true
  | _ => false

def Object.nfix : Object → Nat
  | .nat n => n
  | _ => 0

/-- The standalone `RANK` counts conses and is used here to terminate `ORD<`. -/
def Object.rank : Object → Nat
  | .cons head tail => head.rank + tail.rank + 1
  | _ => 0

private theorem Object.rank_car_le (x : Object) : x.car.rank ≤ x.rank := by
  cases x <;> simp [Object.car, Object.nil, Object.rank] <;> omega

/-- The standalone `ORD<` clauses, including the source's total behavior on other objects. -/
def Object.ordLess : Object → Object → Bool
  | .cons head tail, .cons head' tail' =>
    if head.car ≠ head'.car then head.car.ordLess head'.car
    else if head.cdr ≠ head'.cdr then decide (head.cdr.nfix < head'.cdr.nfix)
    else tail.ordLess tail'
  | .cons _ _, _ => false
  | _, .cons _ _ => true
  | x, y => decide (x.nfix < y.nfix)
termination_by x _ => x.rank
decreasing_by
  all_goals have := Object.rank_car_le head; simp_wf; simp [Object.rank]; omega

/-- The standalone `ORDP` recognizer for canonical ordinal objects. -/
def Object.ordp : Object → Bool
  | .nat _ => true
  | .cons (.cons exponent coeff) rest =>
    exponent.ordp && (exponent != .nat 0) && decide (0 < coeff.nfix) && rest.ordp &&
      (!rest.isCons || rest.car.car.ordLess exponent)
  | _ => false

def variableName (name : String) : Bool := name != "NIL" && name != "T"

def functionName (name : String) : Bool :=
  !["NIL", "QUOTE", "PEQUAL*", "PNOT*", "POR*", "FIRST", "SECOND", "THIRD", "FOURTH", "FIFTH",
    "AND", "OR", "LIST", "COND", "LET", "LET*"].contains name

mutual
  /-- Milawa terms, including applications of lambdas to an explicit actual argument list. -/
  inductive Term where
    | var (name : String)
    | quote (value : Object)
    | call (name : String) (args : Arguments)
    | lambdaApp (formals : List String) (body : Term) (actuals : Arguments)
    deriving DecidableEq, Repr

  /-- A proper list of term arguments. -/
  inductive Arguments where
    | nil
    | cons (head : Term) (tail : Arguments)
    deriving DecidableEq, Repr
end

def Arguments.length : Arguments → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

def Arguments.toList : Arguments → List Term
  | .nil => []
  | .cons head tail => head :: tail.toList

mutual
  /-- Like `logic.term-vars`, only the actuals contribute free variables to a lambda
  application. The body must pass its own closure check. -/
  def Term.freeVars : Term → List String
    | .var name => [name]
    | .quote _ => []
    | .call _ args | .lambdaApp _ _ args => Arguments.freeVars args

  def Arguments.freeVars : Arguments → List String
    | .nil => []
    | .cons arg args => arg.freeVars ++ Arguments.freeVars args
end

/-- The local guard for an applied lambda. Recursive term and arity checks are separate. -/
def lambdaBinderValid (formals : List String) (body : Term) (actuals : Arguments) : Bool :=
  formals.all variableName && decide formals.Nodup &&
    body.freeVars.all formals.contains && (formals.length == actuals.length)

/-- The source base-evaluation guard permits only immediate quoted arguments. -/
def Arguments.quotedValues : Arguments → Option (List Object)
  | .nil => some []
  | .cons (.quote value) tail => (tail.quotedValues).map (value :: ·)
  | .cons _ _ => none

/-- The formula connectives are distinct from object-valued functions such as `EQUAL`. -/
inductive Formula where
  | pequal (lhs rhs : Term)
  | pnot (arg : Formula)
  | por (lhs rhs : Formula)
  deriving DecidableEq, Repr

abbrev ArityTable := List (String × Nat)
abbrev Substitution := List (String × Term)
abbrev Interpretation := String → List Object → Object
abbrev Valuation := String → Object

/-- Actual values bind the corresponding formals in a fresh local valuation. -/
def bindValues (formals : List String) (values : List Object) : Valuation :=
  fun name => ((formals.zip values).lookup name).getD .nil

/-- The primitive operations of the original, unbounded Milawa object model. -/
inductive BaseFunction where
  | unary (run : Object → Object)
  | binary (run : Object → Object → Object)
  | ternary (run : Object → Object → Object → Object)

def BaseFunction.arity : BaseFunction → Nat
  | .unary _ => 1
  | .binary _ => 2
  | .ternary _ => 3

def BaseFunction.eval : BaseFunction → List Object → Option Object
  | .unary f, [a] => some (f a)
  | .binary f, [a, b] => some (f a b)
  | .ternary f, [a, b, c] => some (f a b c)
  | _, _ => none

/-- Exactly the twelve operations in `logic.initial-arity-table`, in source order. -/
def baseFunctions : List (String × BaseFunction) :=
  [("IF", .ternary (fun test yes no => if test = .nil then no else yes)),
   ("EQUAL", .binary (fun a b => .ofBool (decide (a = b)))),
   ("CONSP", .unary (fun x => .ofBool x.isCons)),
   ("CONS", .binary Object.cons),
   ("CAR", .unary Object.car),
   ("CDR", .unary Object.cdr),
   ("SYMBOLP", .unary (fun x => .ofBool x.isSymbol)),
   ("SYMBOL-<", .binary (fun a b => .ofBool (a.symbolName.toList.lex b.symbolName.toList))),
   ("NATP", .unary (fun x => .ofBool x.isNat)),
   ("<", .binary (fun a b => .ofBool (decide (a.nfix < b.nfix)))),
   ("+", .binary (fun a b => .nat (a.nfix + b.nfix))),
   ("-", .binary (fun a b => .nat (a.nfix - b.nfix)))]

def baseArityTable : ArityTable :=
  baseFunctions.map (fun (name, primitive) => (name, primitive.arity))

/-- The interpretation agrees with the object operations on their declared arities.
This condition concerns the primitive function assignments, independently of appeals. -/
def Interpretation.BaseCompatible (interpret : Interpretation) : Prop :=
  ∀ name primitive, baseFunctions.lookup name = some primitive →
    match primitive with
    | .unary f => ∀ a, interpret name [a] = f a
    | .binary f => ∀ a b, interpret name [a, b] = f a b
    | .ternary f => ∀ a b c, interpret name [a, b, c] = f a b c

/-- A total interpretation of the primitives. Other calls may use any interpretation. -/
def baseInterpretation (fallback : Interpretation) : Interpretation := fun name args =>
  ((baseFunctions.lookup name).bind (fun f => f.eval args)).getD (fallback name args)

mutual
  def Term.wellFormed (arity : String → Nat → Bool) : Term → Bool
    | .var name => variableName name
    | .quote _ => true
    | .call name args =>
      functionName name && arity name args.length && wellFormedArgs arity args
    | .lambdaApp formals body actuals =>
      lambdaBinderValid formals body actuals && body.wellFormed arity && wellFormedArgs arity actuals

  def Term.wellFormedArgs (arity : String → Nat → Bool) : Arguments → Bool
    | .nil => true
    | .cons arg args => arg.wellFormed arity && wellFormedArgs arity args
end

def Formula.wellFormed (arity : String → Nat → Bool) : Formula → Bool
  | .pequal lhs rhs => lhs.wellFormed arity && rhs.wellFormed arity
  | .pnot arg => arg.wellFormed arity
  | .por lhs rhs => lhs.wellFormed arity && rhs.wellFormed arity

def Substitution.wellFormed (sigma : Substitution) : Bool :=
  sigma.all (fun (name, term) => variableName name && term.wellFormed (fun _ _ => true))

mutual
  /-- Simultaneous substitution. Replacements are used as given, and a lambda's closed
  body and formal list are preserved while its actual arguments are substituted. -/
  def Term.substitute (sigma : Substitution) : Term → Term
    | .var name => (sigma.lookup name).getD (.var name)
    | .quote value => .quote value
    | .call name args => .call name (substituteArgs sigma args)
    | .lambdaApp formals body actuals => .lambdaApp formals body (substituteArgs sigma actuals)

  def Term.substituteArgs (sigma : Substitution) : Arguments → Arguments
    | .nil => .nil
    | .cons arg args => .cons (arg.substitute sigma) (substituteArgs sigma args)
end

def Formula.substitute (sigma : Substitution) : Formula → Formula
  | .pequal lhs rhs => .pequal (lhs.substitute sigma) (rhs.substitute sigma)
  | .pnot arg => .pnot (arg.substitute sigma)
  | .por lhs rhs => .por (lhs.substitute sigma) (rhs.substitute sigma)

mutual
  def Term.eval (interpret : Interpretation) (env : Valuation) : Term → Object
    | .var name => env name
    | .quote value => value
    | .call name args => interpret name (evalArgs interpret env args)
    | .lambdaApp formals body actuals =>
      body.eval interpret (bindValues formals (evalArgs interpret env actuals))

  def Term.evalArgs (interpret : Interpretation) (env : Valuation) : Arguments → List Object
    | .nil => []
    | .cons arg args => arg.eval interpret env :: evalArgs interpret env args
end

def Formula.holds (interpret : Interpretation) (env : Valuation) : Formula → Prop
  | .pequal lhs rhs => lhs.eval interpret env = rhs.eval interpret env
  | .pnot arg => ¬arg.holds interpret env
  | .por lhs rhs => lhs.holds interpret env ∨ rhs.holds interpret env

def Formula.Valid (interpret : Interpretation) (f : Formula) : Prop :=
  ∀ env, f.holds interpret env

/-- Values recognized by the interpretation's object-valued ORD predicate. -/
def Interpretation.OrdinalValues (interpret : Interpretation) : Type :=
  {value : Object // interpret "ORDP" [value] = .symbol "T"}

/-- The interpretation's strict ordinal order, restricted to recognized values. -/
def Interpretation.ordinalLt (interpret : Interpretation)
    (a b : interpret.OrdinalValues) : Prop :=
  interpret "ORD<" [a.val, b.val] = .symbol "T"

/-- Agreement with the standalone ORD functions at their declared arities. These functions
are outside the base-evaluation whitelist. -/
def Interpretation.OrdinalCompatible (interpret : Interpretation) : Prop :=
  (∀ value, interpret "ORDP" [value] = Object.ofBool value.ordp) ∧
    (∀ a b, interpret "ORD<" [a, b] = Object.ofBool (a.ordLess b))

/-- Assign the standalone ORD operations and retain the caller's other assignments. -/
def ordinalInterpretation (fallback : Interpretation) : Interpretation
  | "ORDP", [value] => Object.ofBool value.ordp
  | "ORD<", [a, b] => Object.ofBool (a.ordLess b)
  | name, args => fallback name args

/-- Collect the equality hypotheses from the right spine in reverse order. The final
equality must apply the same name to exactly the ordered pair of argument lists. -/
def Formula.functionalEquality (formula : Formula) (left right : List Term) : Bool :=
  match formula with
  | .por (.pnot (.pequal a b)) tail => tail.functionalEquality (a :: left) (b :: right)
  | .pequal (.call f xs) (.call g ys) =>
    decide (f = g ∧ xs.toList = left.reverse ∧ ys.toList = right.reverse)
  | _ => false

def baseValue (name : String) (args : Arguments) : Option Object := do
  let primitive ← baseFunctions.lookup name
  let values ← args.quotedValues
  primitive.eval values

/-- Right-associated source disjunction with a nonempty list of summands. -/
def Formula.disjoin (head : Formula) : List Formula → Formula
  | [] => head
  | next :: tail => .por head (next.disjoin tail)

/-- A paired entry from the case and substitution-list fields in an induction appeal. -/
structure InductionBranch where
  condition : Formula
  substitutions : List Substitution
  deriving DecidableEq, Repr

structure InductionData where
  measure : Term
  branches : List InductionBranch
  deriving DecidableEq, Repr

def InductionBranch.step (branch : InductionBranch) (result : Formula) : Formula :=
  let hypotheses := branch.substitutions.map (fun sigma => (result.substitute sigma).pnot)
  result.disjoin (branch.condition.pnot :: hypotheses)

def InductionBranch.decrease (branch : InductionBranch) (measure : Term) (sigma : Substitution) :
    Formula :=
  let comparison := Term.call "ORD<" (.cons (measure.substitute sigma) (.cons measure .nil))
  .por branch.condition.pnot (.pequal comparison (.quote (.symbol "T")))

def InductionData.basis (data : InductionData) (result : Formula) : Formula :=
  result.disjoin (data.branches.map InductionBranch.condition)

def InductionData.ordinal (data : InductionData) : Formula :=
  .pequal (.call "ORDP" (.cons data.measure .nil)) (.quote (.symbol "T"))

/-- The reference checks membership of the exact conclusions, independently of appeal order. -/
def InductionData.obligations (data : InductionData) (result : Formula) : List Formula :=
  data.basis result :: data.ordinal :: data.branches.flatMap fun branch =>
    branch.step result :: branch.substitutions.map (branch.decrease data.measure)

/-- The source uses syntactic guards on the extras. Arity checks apply to the proof conclusions. -/
def InductionData.wellFormed (data : InductionData) : Bool :=
  data.measure.wellFormed (fun _ _ => true) && data.branches.all fun branch =>
    branch.condition.wellFormed (fun _ _ => true) && branch.substitutions.all Substitution.wellFormed

inductive Method where
  | axiom | theorem | propositionalSchema | expansion | contraction
  | associativity | cut | instantiation | functionalEquality | baseEval | betaReduction
  | commuteOr
  | induction (data : InductionData)
  | unsupported (name : String)
  deriving DecidableEq, Repr

/-- An appeal has a method, claimed conclusion, ordered subappeals and optional extras.
The structured induction extras are carried by the induction method. -/
inductive Appeal where
  | node (method : Method) (conclusion : Formula) (subproofs : List Appeal)
    (extras : Option Substitution)
  deriving Repr

def Appeal.conclusion : Appeal → Formula
  | .node _ result _ _ => result

structure Context where
  arities : ArityTable
  axioms : List Formula
  theorems : List Formula := []
  /-- Enable the closed primitive evaluation rule. Soundness requires a compatible interpretation. -/
  baseEval : Bool := false
  /-- Enable induction. Soundness requires well-foundedness on the interpretation's ordinals. -/
  induction : Bool := false
  deriving DecidableEq

def Context.Valid (interpret : Interpretation) (ctx : Context) : Prop :=
  (∀ f ∈ ctx.axioms, f.Valid interpret) ∧ (∀ f ∈ ctx.theorems, f.Valid interpret)

/-- The order and orientation of premises are part of every rule's encoding. -/
def checkStepWithArity (ctx : Context) (arity : String → Nat → Bool) (method : Method) (result : Formula)
    (premises : List Formula) (extras : Option Substitution) : Bool :=
  result.wellFormed arity &&
  match method, result, premises, extras with
  | .axiom, f, [], none => decide (f ∈ ctx.axioms)
  | .theorem, f, [], none => decide (f ∈ ctx.theorems)
  | .propositionalSchema, .por (.pnot a) b, [], none => decide (a = b)
  | .expansion, .por _ b, [p], none => decide (b = p)
  | .contraction, f, [.por a b], none => decide (a = f ∧ b = f)
  | .associativity, .por (.por a b) c, [.por x (.por y z)], none =>
    decide (a = x ∧ b = y ∧ c = z)
  | .cut, .por b c, [.por a x, .por (.pnot a') y], none =>
    decide (a = a' ∧ b = x ∧ c = y)
  | .instantiation, f, [p], sigma =>
    let bindings := sigma.getD []
    Substitution.wellFormed bindings && decide (p.substitute bindings = f)
  | .functionalEquality, f, [], none => f.functionalEquality [] []
  | .baseEval, .pequal (.call name args) (.quote value), [], none =>
    ctx.baseEval && decide (baseValue name args = some value)
  | .betaReduction, .pequal (.lambdaApp formals body actuals) rhs, [], none =>
    decide (body.substitute (formals.zip actuals.toList) = rhs)
  | .induction data, f, _, none =>
    ctx.induction && data.wellFormed && (data.obligations f).all (fun p => decide (p ∈ premises))
  | _, _, _, _ => false

def listArity (table : ArityTable) (name : String) (count : Nat) : Bool :=
  table.lookup name == some count

def checkStep (ctx : Context) : Method → Formula → List Formula → Option Substitution → Bool :=
  checkStepWithArity ctx (listArity ctx.arities)

mutual
  def Appeal.checkWithArity (ctx : Context) (arity : String → Nat → Bool) : Appeal → Bool
    | .node method result subproofs extras =>
      checkStepWithArity ctx arity method result (subproofs.map conclusion) extras &&
        checkListWithArity ctx arity subproofs

  def Appeal.checkListWithArity (ctx : Context) (arity : String → Nat → Bool) : List Appeal → Bool
    | [] => true
    | proof :: proofs => proof.checkWithArity ctx arity && checkListWithArity ctx arity proofs
end

def Appeal.check (ctx : Context) : Appeal → Bool :=
  checkWithArity ctx (listArity ctx.arities)

def Appeal.checkList (ctx : Context) : List Appeal → Bool :=
  checkListWithArity ctx (listArity ctx.arities)

theorem Appeal.check_node (ctx : Context) (method : Method) (result : Formula)
    (premises : List Appeal) (extras : Option Substitution) :
    check ctx (.node method result premises extras) =
      (checkStep ctx method result (premises.map conclusion) extras && checkList ctx premises) :=
  rfl

theorem Appeal.checkList_cons (ctx : Context) (head : Appeal) (tail : List Appeal) :
    checkList ctx (head :: tail) = (head.check ctx && checkList ctx tail) :=
  rfl

structure VerifyEvent where
  name : String
  statement : Formula
  appeal : Appeal
  deriving Repr

/-- After VERIFY the exact checked conclusion is available to subsequent theorem appeals. -/
def VerifyEvent.applyWith (event : VerifyEvent) (ctx : Context)
    (checkProof : Context → Appeal → Bool) : Option Context :=
  if event.statement = event.appeal.conclusion ∧ checkProof ctx event.appeal = true then
    some { ctx with theorems := event.statement :: ctx.theorems }
  else none

def VerifyEvent.apply (event : VerifyEvent) (ctx : Context) : Option Context :=
  event.applyWith ctx Appeal.check

/-- The standalone initial arities and the three initial axioms used in the first two appeals. -/
def prefixContext : Context where
  arities := [("RANK", 1), ("ORDP", 1), ("ORD<", 2)] ++ baseArityTable
  axioms :=
    let eq (x y : String) := Formula.pequal (.var x) (.var y)
    [.pequal (.var "X") (.var "X"),
      .por (.pnot (eq "X1" "Y1")) (.por (.pnot (eq "X2" "Y2"))
        (.por (.pnot (eq "X1" "X2")) (eq "Y1" "Y2"))),
      .pnot (.pequal (.quote (.symbol "T")) (.quote .nil))]

end Silmaril.Milawa
