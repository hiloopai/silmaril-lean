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

def variableName (name : String) : Bool := name != "NIL" && name != "T"

def functionName (name : String) : Bool :=
  !["NIL", "QUOTE", "PEQUAL*", "PNOT*", "POR*", "FIRST", "SECOND", "THIRD", "FOURTH", "FIFTH",
    "AND", "OR", "LIST", "COND", "LET", "LET*"].contains name

mutual
  /-- Variables, quoted objects and named applications. Applied lambdas are outside this fragment. -/
  inductive Term where
    | var (name : String)
    | quote (value : Object)
    | call (name : String) (args : Arguments)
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

mutual
  def Term.wellFormed (arity : String → Nat → Bool) : Term → Bool
    | .var name => variableName name
    | .quote _ => true
    | .call name args =>
      functionName name && arity name args.length && wellFormedArgs arity args

  def Term.wellFormedArgs (arity : String → Nat → Bool) : Arguments → Bool
    | .nil => true
    | .cons arg args => arg.wellFormed arity && wellFormedArgs arity args
end

def Formula.wellFormed (arity : String → Nat → Bool) : Formula → Bool
  | .pequal lhs rhs => lhs.wellFormed arity && rhs.wellFormed arity
  | .pnot arg => arg.wellFormed arity
  | .por lhs rhs => lhs.wellFormed arity && rhs.wellFormed arity

mutual
  /-- Simultaneous substitution. Replacements are not traversed again. -/
  def Term.substitute (sigma : Substitution) : Term → Term
    | .var name => (sigma.lookup name).getD (.var name)
    | .quote value => .quote value
    | .call name args => .call name (substituteArgs sigma args)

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

inductive Method where
  | axiom | theorem | propositionalSchema | expansion | contraction
  | associativity | cut | instantiation
  | unsupported (name : String)
  deriving DecidableEq, Repr

/-- An appeal has a method, claimed conclusion, ordered subappeals and optional extras.
Only a substitution map can serve as nonempty extras in the supported fragment. -/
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

def Context.Valid (interpret : Interpretation) (ctx : Context) : Prop :=
  (∀ f ∈ ctx.axioms, f.Valid interpret) ∧ (∀ f ∈ ctx.theorems, f.Valid interpret)

/-- The order and orientation of premises are part of every rule's encoding. -/
def checkStep (ctx : Context) (method : Method) (result : Formula)
    (premises : List Formula) (extras : Option Substitution) : Bool :=
  result.wellFormed (fun name count => ctx.arities.lookup name == some count) &&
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
    bindings.all (fun (name, term) => variableName name && term.wellFormed (fun _ _ => true)) &&
      decide (p.substitute bindings = f)
  | _, _, _, _ => false

mutual
  def Appeal.check (ctx : Context) : Appeal → Bool
    | .node method result subproofs extras =>
      checkStep ctx method result (subproofs.map conclusion) extras && checkList ctx subproofs

  def Appeal.checkList (ctx : Context) : List Appeal → Bool
    | [] => true
    | proof :: proofs => proof.check ctx && checkList ctx proofs
end

structure VerifyEvent where
  name : String
  statement : Formula
  appeal : Appeal
  deriving Repr

/-- After VERIFY the exact checked conclusion is available to subsequent theorem appeals. -/
def VerifyEvent.apply (event : VerifyEvent) (ctx : Context) : Option Context :=
  if event.statement = event.appeal.conclusion ∧ event.appeal.check ctx = true then
    some { ctx with theorems := event.statement :: ctx.theorems }
  else none

/-- The standalone initial arities and the three initial axioms used in the first two appeals. -/
def prefixContext : Context where
  arities := [("RANK", 1), ("ORDP", 1), ("ORD<", 2),
    ("IF", 3), ("EQUAL", 2), ("CONSP", 1), ("CONS", 2), ("CAR", 1), ("CDR", 1),
    ("SYMBOLP", 1), ("SYMBOL-<", 2), ("NATP", 1), ("<", 2), ("+", 2), ("-", 2)]
  axioms :=
    let eq (x y : String) := Formula.pequal (.var x) (.var y)
    [.pequal (.var "X") (.var "X"),
      .por (.pnot (eq "X1" "Y1")) (.por (.pnot (eq "X2" "Y2"))
        (.por (.pnot (eq "X1" "X2")) (eq "Y1" "Y2"))),
      .pnot (.pequal (.quote (.symbol "T")) (.quote .nil))]

end Silmaril.Milawa
