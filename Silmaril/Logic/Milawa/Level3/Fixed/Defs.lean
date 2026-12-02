module

public import Silmaril.Logic.Milawa.Level3.Context.Defs

/-!
The fixed source recognizers match one pattern for the claim and one for each
ordered child. Formula variables bind whole formulas. Term variables can occur
inside equality or call patterns and bind whole terms, including applied lambdas.
-/

@[expose] public section

namespace Silmaril.Milawa.Level3.Fixed

inductive TermPattern where
  | hole (name : String)
  | literal (term : Term)
  | call (name : String) (args : List TermPattern)
  deriving Repr

inductive FormulaPattern where
  | hole (name : String)
  | equal (lhs rhs : TermPattern)
  | neg (arg : FormulaPattern)
  | or (lhs rhs : FormulaPattern)
  deriving Repr

structure Env where
  terms : String → Term
  formulas : String → Formula

structure Holes where
  terms : List String := []
  formulas : List String := []

def Holes.append (a b : Holes) : Holes :=
  ⟨a.terms ++ b.terms, a.formulas ++ b.formulas⟩

def Holes.within (needed scope : Holes) : Bool :=
  needed.terms.all (scope.terms.contains ·) && needed.formulas.all (scope.formulas.contains ·)

mutual
  def TermPattern.eval (env : Env) : TermPattern → Term
    | .hole name => env.terms name
    | .literal term => term
    | .call name args => .call name (evalArgs env args)

  def TermPattern.evalArgs (env : Env) : List TermPattern → Arguments
    | [] => .nil
    | a :: as => .cons (a.eval env) (evalArgs env as)
end

mutual
  def TermPattern.holes : TermPattern → List String
    | .hole name => [name]
    | .literal _ => []
    | .call _ args => holesArgs args

  def TermPattern.holesArgs : List TermPattern → List String
    | [] => []
    | a :: as => a.holes ++ holesArgs as
end

def FormulaPattern.eval (env : Env) : FormulaPattern → Formula
  | .hole name => env.formulas name
  | .equal l r => .pequal (l.eval env) (r.eval env)
  | .neg p => .pnot (p.eval env)
  | .or p q => .por (p.eval env) (q.eval env)

def FormulaPattern.holes : FormulaPattern → Holes
  | .hole name => { formulas := [name] }
  | .equal l r => { terms := l.holes ++ r.holes }
  | .neg p => p.holes
  | .or p q => p.holes.append q.holes

def holesFormulas : List FormulaPattern → Holes
  | [] => {}
  | p :: ps => p.holes.append (holesFormulas ps)

structure Captures where
  terms : List (String × Term) := []
  formulas : List (String × Formula) := []

def Captures.append (a b : Captures) : Captures :=
  ⟨a.terms ++ b.terms, a.formulas ++ b.formulas⟩

def Captures.env (bs : Captures) : Env :=
  ⟨fun name => (bs.terms.lookup name).getD (.quote .nil),
   fun name => (bs.formulas.lookup name).getD (.pequal (.quote .nil) (.quote .nil))⟩

def Holes.bind (holes : Holes) (env : Env) : Captures :=
  ⟨holes.terms.map fun name => (name, env.terms name),
   holes.formulas.map fun name => (name, env.formulas name)⟩

mutual
  def TermPattern.capture : TermPattern → Term → Option Captures
    | .hole name, t => some { terms := [(name, t)] }
    | .literal expected, t => if t = expected then some {} else none
    | .call expected patterns, .call name args =>
      if name = expected then captureArgs patterns args else none
    | _, _ => none

  def TermPattern.captureArgs : List TermPattern → Arguments → Option Captures
    | [], .nil => some {}
    | p :: ps, .cons a args => return (← p.capture a).append (← captureArgs ps args)
    | _, _ => none
end

def FormulaPattern.capture : FormulaPattern → Formula → Option Captures
  | .hole name, f => some { formulas := [(name, f)] }
  | .equal l r, .pequal a b => return (← l.capture a).append (← r.capture b)
  | .neg p, .pnot f => p.capture f
  | .or p q, .por a b => return (← p.capture a).append (← q.capture b)
  | _, _ => none

def captureFormulas : List FormulaPattern → List Formula → Option Captures
  | [], [] => some {}
  | p :: ps, f :: fs => return (← p.capture f).append (← captureFormulas ps fs)
  | _, _ => none

inductive Guard where
  | constant (term : TermPattern)
  | distinct (lhs rhs : TermPattern)
  deriving Repr

def Guard.isQuoted : Term → Bool
  | .quote _ => true
  | _ => false

def Guard.check (env : Env) : Guard → Bool
  | .constant p => isQuoted (p.eval env)
  | .distinct p q => decide (p.eval env ≠ q.eval env)

def Guard.holes : Guard → List String
  | .constant p => p.holes
  | .distinct p q => p.holes ++ q.holes

structure Schema where
  name : String
  result : FormulaPattern
  premises : List FormulaPattern
  terms : List TermPattern
  formulas : List FormulaPattern
  guards : List Guard
  deriving Repr

def Schema.holes (s : Schema) : Holes := holesFormulas (s.result :: s.premises)

/-- Every supplied pattern and guard in the catalog uses variables captured
by matching the conclusion or an ordered child. -/
def Schema.bound (s : Schema) : Bool :=
  (Holes.mk (TermPattern.holesArgs s.terms ++ s.guards.flatMap Guard.holes) []).within s.holes &&
    (holesFormulas s.formulas).within s.holes

def Schema.checkSupplied (s : Schema) (ctx : Context) (env : Env) : Bool :=
  s.terms.all (fun p => (p.eval env).wellFormed ctx.hasArity (fun _ => true)) &&
  s.formulas.all (fun p => (p.eval env).wellFormed ctx.hasArity) &&
  s.guards.all (Guard.check env)

/-- Check the source recognizer and return its common substitution. -/
def Schema.matchStep (s : Schema) (ctx : Context) (tag : String)
    (claim : Formula) (children : List Formula) (extras : Extras) : Option Env := do
  if tag != s.name || !extras.isNil then none else
    let bs ← captureFormulas (s.result :: s.premises) (claim :: children)
    let env := bs.env
    if decide ((s.result :: s.premises).map (FormulaPattern.eval env) = claim :: children) &&
        s.checkSupplied ctx env then some env else none

def Schema.check (s : Schema) (ctx : Context) (tag : String)
    (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  (s.matchStep ctx tag claim children extras).isSome

/-- The pinned shape, NIL extras and supplied-formula, term and side checks. -/
def Schema.SourceAccepts (s : Schema) (ctx : Context) (tag : String)
    (claim : Formula) (children : List Formula) (extras : Extras) : Prop :=
  tag = s.name ∧ extras.isNil = true ∧
    ∃ env : Env, s.result.eval env = claim ∧
      s.premises.map (FormulaPattern.eval env) = children ∧ s.checkSupplied ctx env = true

end Silmaril.Milawa.Level3.Fixed
