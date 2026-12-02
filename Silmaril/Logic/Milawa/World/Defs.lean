module

public import Silmaril.Logic.Milawa.ClauseRewrite.Defs

@[expose] public section

namespace Silmaril.Milawa

/-- A source rule with empty hypotheses, syntax restrictions and critical hypotheses. -/
structure WorldRule where
  name : String
  kind : String
  equiv : String
  lhs : Term
  rhs : Term
  deriving Repr

def WorldRule.valid (ctx : Context) (rule : WorldRule) : Bool :=
  functionName rule.equiv && ctx.hasArity rule.equiv 2 &&
    ClauseRewrite.termAtbl ctx rule.lhs && ClauseRewrite.termAtbl ctx rule.rhs &&
    decide (ClauseRewrite.literal (.call rule.equiv (.cons rule.lhs (.cons rule.rhs .nil)))
      ∈ ctx.theorems)

def WorldRule.leadingSymbol (rule : WorldRule) : String :=
  match rule.lhs with
  | .call name _ => name
  | _ => "NIL"

/-- The pinned theory tree groups every rule at a node by the leading symbol of
its LHS. The source recognizer does not require an ordered or balanced tree. -/
inductive Theory where
  | empty
  | node (name : String) (left right : Theory) (rules : List (String × List WorldRule))
  deriving Repr

def Theory.valid (ctx : Context) : Theory → Bool
  | .empty => true
  | .node name left right rules =>
    left.valid ctx && right.valid ctx &&
      rules.all fun (_, row) => row.all fun rule =>
        rule.leadingSymbol == name && rule.valid ctx

/-- World fields used by these two rewriters, together with the world-wide
arity and environment inputs. The remaining source metadata is inert here. -/
structure World where
  index : Nat
  betaMode : String := "NIL"
  urwn : Nat := 0
  rlimit : Nat := 0
  assmPrimary : Bool := false
  assmSecondary : Bool := false
  assmDirect : Bool := false
  assmNegative : Bool := false
  theories : List (String × Theory) := []
  definitions : List Definition := []
  allRules : List WorldRule := []

def World.find (index : Nat) : List World → Option World
  | [] => none
  | world :: rest => if world.index = index then some world else find index rest

/-- Source cdr of a missing theory lookup is NIL, the empty theory. -/
def World.theory (world : World) (name : String) : Theory :=
  (world.theories.lookup name).getD .empty

def World.assumptionsDisabled (world : World) : Bool :=
  !(world.assmPrimary || world.assmSecondary || world.assmDirect || world.assmNegative)

def World.definitionValid (ctx : Context) (d : Definition) : Bool :=
  d.formals.all variableName && decide d.formals.Nodup &&
    d.equation.wellFormed ctx.hasArity && d.body.wellFormed ctx.hasArity d.formals.contains &&
    decide (d.equation ∈ ctx.axioms)

/-- World arities and environment are checked across the entire supplied
theory map, allrules, and definitions. The typed scope uses the
empty-hypothesis rule format. -/
def World.valid (ctx : Context) (world : World) : Bool :=
  world.theories.all (fun (_, theory) => theory.valid ctx) &&
    world.allRules.all (WorldRule.valid ctx) && world.definitions.all (World.definitionValid ctx)

/-- Validate the supplied table in the live proof context and resolve its first index match. -/
def World.resolve (ctx : Context) (index : Nat) (worlds : List World) : Option World :=
  if worlds.all (World.valid ctx) then World.find index worlds else none

/-- The projected source control. The variable/identity fragment consults the
beta mode. Named-call extensions also need the selected theory and definitions. -/
structure RewriteControl where
  betaMode : String
  theory : Theory
  definitions : List Definition

def World.control (world : World) (theoryName : String) : RewriteControl :=
  ⟨world.betaMode, world.theory theoryName, world.definitions⟩

end Silmaril.Milawa
